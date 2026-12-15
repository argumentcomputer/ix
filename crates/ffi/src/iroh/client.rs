use iroh::{
  Endpoint, EndpointAddr, EndpointId, RelayMode, RelayUrl, SecretKey,
  TransportAddr, endpoint::presets,
};
use n0_error::{Result, StdResultExt};
use std::net::SocketAddr;
use tracing::info;
use tracing_subscriber::layer::SubscriberExt;
use tracing_subscriber::util::SubscriberInitExt;
use tracing_subscriber::{EnvFilter, fmt};

use crate::iroh::common::{IX_STORE_ALPN, READ_SIZE_LIMIT, Request, Response};

// Largely taken from https://github.com/n0-computer/iroh/blob/main/iroh/examples/connect.rs
pub async fn connect(
  node_id: &str,
  addrs: &[String],
  relay_url: &str,
  request: Request,
) -> Result<Response> {
  // Honor `RUST_LOG` if set, otherwise default to `warn` to keep client output clean.
  let filter = EnvFilter::try_from_default_env()
    .unwrap_or_else(|_| EnvFilter::new("warn"));
  let _ = tracing_subscriber::registry()
    .with(fmt::layer().with_writer(std::io::stderr))
    .with(filter)
    .try_init();
  let secret_key = {
    let mut bytes = [0u8; 32];
    getrandom::fill(&mut bytes)
      .map_err(|e| n0_error::anyerr!("failed to generate random bytes: {e}"))?;
    SecretKey::from(bytes)
  };
  eprintln!("public key: {}", secret_key.public());

  // Build a `Endpoint`, which uses PublicKeys as node identifiers, uses QUIC for directly connecting to other nodes, and uses the relay protocol and relay servers to holepunch direct connections between nodes when there are NATs or firewalls preventing direct connections. If no direct connection can be made, packets are relayed over the relay servers.
  let endpoint = Endpoint::builder(presets::N0)
        // The secret key is used to authenticate with other nodes. The PublicKey portion of this secret key is how we identify nodes, often referred to as the `node_id` in our codebase.
        .secret_key(secret_key)
        // Set the ALPN protocols this endpoint will accept on incoming connections
        .alpns(vec![IX_STORE_ALPN.to_vec()])
        // `RelayMode::Default` means that we will use the default relay servers to holepunch and relay.
        // Use `RelayMode::Custom` to pass in a `RelayMap` with custom relay urls.
        // Use `RelayMode::Disable` to disable holepunching and relaying over HTTPS
        // If you want to experiment with relaying using your own relay server, you must pass in the same custom relay url to both the `listen` code AND the `connect` code
        .relay_mode(RelayMode::Default)
        // You can choose an address to bind to, but passing in `None` will bind the socket to a random available port
        .bind()
        .await?;

  // wait for the endpoint to be online
  endpoint.online().await;

  let endpoint_addr = endpoint.addr();
  let me = endpoint.id();
  eprintln!("endpoint id: {me}");
  eprintln!("endpoint listening addresses:");
  for addr in endpoint_addr.ip_addrs() {
    eprintln!("\t{addr}")
  }

  // Build a `EndpointAddr` from the endpoint_id, relay url, and UDP addresses.
  let parsed_addrs = addrs
    .iter()
    .map(|s| s.parse::<SocketAddr>().map(TransportAddr::Ip))
    .collect::<std::result::Result<Vec<_>, _>>()
    .anyerr()?;
  let relay = relay_url.parse::<RelayUrl>().anyerr()?;
  let all_addrs = parsed_addrs
    .into_iter()
    .chain(std::iter::once(TransportAddr::Relay(relay)));
  let addr = EndpointAddr::from_parts(
    node_id.parse::<EndpointId>().anyerr()?,
    all_addrs,
  );

  // Attempt to connect, over the given ALPN.
  // Returns a Quinn connection.
  let conn = endpoint.connect(addr, IX_STORE_ALPN).await?;
  info!("connected");

  // Use the Quinn API to send and recv content.
  let (mut send, mut recv) = conn.open_bi().await.anyerr()?;

  let request_bytes = request.to_bytes().anyerr()?;
  send.write_all(&request_bytes).await.anyerr()?;

  // Call `finish` to close the send side of the connection gracefully.
  send.finish().anyerr()?;
  let message = recv.read_to_end(READ_SIZE_LIMIT).await.anyerr()?;
  let response =
    Response::from_bytes(&message).map_err(|e| n0_error::anyerr!("{e}"))?;

  // Close the connection, then wait for the endpoint to flush.
  conn.close(0u32.into(), b"done");
  endpoint.close().await;

  Ok(response)
}
