use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};
use std::time::Duration;

use iroh::{
  Endpoint, RelayMode, SecretKey,
  endpoint::{ConnectionError, presets},
};
use n0_error::StdResultExt;
use tracing::{debug, info, warn};
use tracing_subscriber::layer::SubscriberExt;
use tracing_subscriber::util::SubscriberInitExt;
use tracing_subscriber::{EnvFilter, fmt};

use crate::iroh::common::{
  GetResponse, IX_STORE_ALPN, PutResponse, READ_SIZE_LIMIT, Request, Response,
};

/// Maximum concurrent active connections handled by `serve` (`IX-34`).
const MAX_CONCURRENT_CONNECTIONS: usize = 64;
/// Maximum total bytes retained in the in-memory store (`IX-34`).
const MAX_STORE_BYTES: usize = 256 * 1024 * 1024;
/// Maximum distinct entries retained in the in-memory store (`IX-34`).
const MAX_STORE_ENTRIES: usize = 16_384;
/// Timeout for completing an incoming QUIC handshake (`IX-34`).
const HANDSHAKE_TIMEOUT: Duration = Duration::from_secs(10);
/// Timeout for receiving a request stream after handshake (`IX-34`).
const REQUEST_TIMEOUT: Duration = Duration::from_secs(30);

struct BoundedStore {
  entries: BTreeMap<String, Vec<u8>>,
  total_bytes: usize,
}

impl BoundedStore {
  fn new() -> Self {
    Self { entries: BTreeMap::new(), total_bytes: 0 }
  }

  fn insert(&mut self, hash: String, bytes: Vec<u8>) -> Result<(), String> {
    if self.entries.contains_key(&hash) {
      return Ok(());
    }
    if self.entries.len() >= MAX_STORE_ENTRIES {
      return Err(format!(
        "store entry quota exceeded (max {MAX_STORE_ENTRIES} entries)"
      ));
    }
    let next_bytes = self
      .total_bytes
      .checked_add(bytes.len())
      .ok_or_else(|| "store byte quota overflow".to_owned())?;
    if next_bytes > MAX_STORE_BYTES {
      return Err(format!(
        "store byte quota exceeded (max {MAX_STORE_BYTES} bytes)"
      ));
    }
    self.total_bytes = next_bytes;
    self.entries.insert(hash, bytes);
    Ok(())
  }

  fn get(&self, hash: &str) -> Option<&Vec<u8>> {
    self.entries.get(hash)
  }
}

// Largely taken from https://github.com/n0-computer/iroh/blob/main/iroh/examples/listen.rs
pub async fn serve() -> n0_error::Result<()> {
  // Honor `RUST_LOG` if set, otherwise default to `info`.
  let filter = EnvFilter::try_from_default_env()
    .unwrap_or_else(|_| EnvFilter::new("info"));
  let _ = tracing_subscriber::registry()
    .with(fmt::layer())
    .with(filter)
    .try_init();
  let secret_key = {
    let mut bytes = [0u8; 32];
    getrandom::fill(&mut bytes)
      .map_err(|e| n0_error::anyerr!("failed to generate random bytes: {e}"))?;
    SecretKey::from(bytes)
  };
  println!("public key: {}", secret_key.public());

  // Build a `Endpoint`, which uses PublicKeys as node identifiers, uses QUIC for directly connecting to other nodes, and uses the relay protocol and relay servers to holepunch direct connections between nodes when there are NATs or firewalls preventing direct connections. If no direct connection can be made, packets are relayed over the relay servers.
  let endpoint = Endpoint::builder(presets::N0)
        // The secret key is used to authenticate with other nodes. The PublicKey portion of this secret key is how we identify nodes, often referred to as the `node_id` in our codebase.
        .secret_key(secret_key)
        // set the ALPN protocols this endpoint will accept on incoming connections
        .alpns(vec![IX_STORE_ALPN.to_vec()])
        // `RelayMode::Default` means that we will use the default relay servers to holepunch and relay.
        // Use `RelayMode::Custom` to pass in a `RelayMap` with custom relay urls.
        // Use `RelayMode::Disable` to disable holepunching and relaying over HTTPS
        // If you want to experiment with relaying using your own relay server, you must pass in the same custom relay url to both the `listen` code AND the `connect` code
        .relay_mode(RelayMode::Default)
        // you can choose a port to bind to, but passing in `0` will bind the socket to a random available port
        .bind()
        .await?;

  let me = endpoint.id();
  println!("endpoint id: {me}");
  println!("endpoint listening addresses:");

  // wait for the endpoint to be online
  endpoint.online().await;
  let endpoint_addr = endpoint.addr();

  let local_addrs = endpoint_addr
    .ip_addrs()
    .map(|addr| {
      let addr = addr.to_string();
      println!("\t{addr}");
      addr
    })
    .collect::<Vec<_>>()
    .join(",");
  let relay_url = endpoint_addr
    .relay_urls()
    .next()
    .ok_or_else(|| n0_error::anyerr!("missing relay"))?;
  println!("endpoint relay server url: {relay_url}");
  println!("\nin a separate terminal run:");

  println!(
    "\tix dev net put --node-id {me} --addrs {local_addrs} --relay-url {relay_url} <--input|--file> <input|/path/to/file>"
  );
  println!(
    "\tix dev net get --node-id {me} --addrs {local_addrs} --relay-url {relay_url} <hash>"
  );

  let store: Arc<Mutex<BoundedStore>> =
    Arc::new(Mutex::new(BoundedStore::new()));
  let conn_limit =
    Arc::new(tokio::sync::Semaphore::new(MAX_CONCURRENT_CONNECTIONS));
  // accept incoming connections, returns a normal QUIC connection
  while let Some(incoming) = endpoint.accept().await {
    let permit = match conn_limit.clone().try_acquire_owned() {
      Ok(p) => p,
      Err(_) => {
        warn!(
          "rejecting incoming connection: concurrency limit ({MAX_CONCURRENT_CONNECTIONS}) reached"
        );
        continue;
      },
    };
    let mut accepting = match incoming.accept() {
      Ok(accepting) => accepting,
      Err(err) => {
        warn!("incoming connection failed: {err:#}");
        drop(permit);
        continue;
      },
    };
    let store_clone = store.clone();
    // Spawn handshake + request handling per connection so a slow or malformed peer
    // cannot stall or terminate the accept loop (`IX-34`).
    tokio::spawn(async move {
      let _permit = permit;
      let alpn =
        match tokio::time::timeout(HANDSHAKE_TIMEOUT, accepting.alpn()).await {
          Ok(Ok(a)) => a,
          Ok(Err(err)) => {
            warn!("incoming ALPN negotiation failed: {err:#}");
            return n0_error::Ok(());
          },
          Err(_) => {
            warn!("incoming ALPN negotiation timed out");
            return n0_error::Ok(());
          },
        };
      if alpn.as_slice() != IX_STORE_ALPN {
        warn!("rejecting unexpected ALPN {}", String::from_utf8_lossy(&alpn));
        return n0_error::Ok(());
      }
      let conn = match tokio::time::timeout(HANDSHAKE_TIMEOUT, accepting).await
      {
        Ok(Ok(c)) => c,
        Ok(Err(err)) => {
          warn!("incoming QUIC handshake failed: {err:#}");
          return n0_error::Ok(());
        },
        Err(_) => {
          warn!("incoming QUIC handshake timed out");
          return n0_error::Ok(());
        },
      };
      let endpoint_id = conn.remote_id();
      info!(
        "new connection from {endpoint_id} with ALPN {}",
        String::from_utf8_lossy(&alpn),
      );
      // accept a bi-directional QUIC connection with a bounded timeout
      let (mut send, mut recv) =
        match tokio::time::timeout(REQUEST_TIMEOUT, conn.accept_bi()).await {
          Ok(Ok(pair)) => pair,
          Ok(Err(err)) => {
            warn!("accept_bi from {endpoint_id} failed: {err:#}");
            return n0_error::Ok(());
          },
          Err(_) => {
            warn!("accept_bi from {endpoint_id} timed out");
            return n0_error::Ok(());
          },
        };
      debug!("accepted bi stream, waiting for data...");
      let message = match tokio::time::timeout(
        REQUEST_TIMEOUT,
        recv.read_to_end(READ_SIZE_LIMIT),
      )
      .await
      {
        Ok(Ok(m)) => m,
        Ok(Err(err)) => {
          warn!("read from {endpoint_id} failed: {err:#}");
          return n0_error::Ok(());
        },
        Err(_) => {
          warn!("read from {endpoint_id} timed out");
          return n0_error::Ok(());
        },
      };
      let request =
        Request::from_bytes(&message).map_err(|e| n0_error::anyerr!("{e}"))?;

      let response: Response = match request {
        Request::Put(put_request) => {
          let hash =
            blake3::hash(&put_request.bytes).to_hex().as_str().to_owned();
          let inserted = store_clone
            .lock()
            .map_err(|e| n0_error::anyerr!("store mutex poisoned: {e}"))?
            .insert(hash.clone(), put_request.bytes);
          match inserted {
            Ok(()) => {
              println!("received PUT request for bytes with hash {hash}");
              let message = format!("pinned hash {hash}\nat endpoint ID {me}");
              Response::Put(PutResponse { is_err: false, message, hash })
            },
            Err(err) => {
              warn!("rejected PUT {hash}: {err}");
              Response::Put(PutResponse { is_err: true, message: err, hash })
            },
          }
        },
        Request::Get(get_request) => {
          println!(
            "received GET request for bytes with hash {}",
            get_request.hash
          );
          let guard = store_clone
            .lock()
            .map_err(|e| n0_error::anyerr!("store mutex poisoned: {e}"))?;
          if let Some(bytes) = guard.get(&get_request.hash) {
            let message =
              format!("retrieved bytes for hash {}", get_request.hash);
            Response::Get(GetResponse {
              is_err: false,
              message,
              hash: get_request.hash,
              bytes: bytes.clone(),
            })
          } else {
            let message = format!(
              "error: failed to retrieve bytes at {}",
              get_request.hash
            );
            Response::Get(GetResponse {
              is_err: true,
              message,
              hash: get_request.hash,
              bytes: vec![],
            })
          }
        },
      };

      let response_bytes = response.to_bytes().anyerr()?;
      println!("sending {} byte response", response_bytes.len());
      send.write_all(&response_bytes).await.anyerr()?;
      println!("response sent, finishing stream");
      // call `finish` to close the connection gracefully
      send.finish().anyerr()?;
      println!("stream finished");

      // We sent the last message, so wait for the client to close the connection once
      // it received this message.
      let res = tokio::time::timeout(Duration::from_secs(3), async move {
        let closed = conn.closed().await;
        if !matches!(closed, ConnectionError::ApplicationClosed(_)) {
          println!(
            "endpoint {endpoint_id} disconnected with an error: {closed:#}"
          );
        }
      })
      .await;
      if res.is_err() {
        println!("endpoint {endpoint_id} did not disconnect within 3 seconds");
      }
      n0_error::Ok(())
    });
  }
  // stop with SIGINT (ctrl-c)

  Ok(())
}
