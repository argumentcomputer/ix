import IxDE.Infra.Aws.SigV4
import IxDE.Infra.Aws.Xml
import IxDE.Infra.Aws.CeDecode
import IxDE.Infra.Aws.DiskWal
import IxDE.Infra.Aws.Transport
import IxDE.Infra.Aws.Actuator

/-!
# `IxDE.Infra.Aws` — Pure-Lean AWS SigV4 Actuator, E0 Disk WAL & Outer-Boundary Adapters

100% pure-Lean/Ix replacement for the removed Rust `crates/ix-aws`:
- `IxDE.Infra.Aws.SigV4`: pure-Lean FIPS 180-4 SHA-256, RFC 2104 HMAC-SHA256, Base64,
  Howard Hinnant UTC calendar + strict `parseAmzDate`, redacted `AwsCredentials`, SigV4 sign/verify.
- `IxDE.Infra.Aws.Xml`: single-pass entity unescaping & comment/CDATA/PI-safe XML tag scanner.
- `IxDE.Infra.Aws.CeDecode`: zero-dependency structural Cost Explorer response parser (ZERO JSON
  imports, duplicate-key rejection, `Unit == "USD"`, exact integer cents).
- `IxDE.Infra.Aws.DiskWal`: atomic `write-tmp -> fsync(file) -> rename -> fsync(dir)` `E9 23` WAL
  with full `64 B` `B2M16` filenames, identity checks, and propagated directory `fsync` errors.
- `IxDE.Infra.Aws.Transport`: CRLF/request-smuggling validation, trailing-dot DNS live-AWS guard,
  bounded HTTP/1.1 response parser, opt-in `curl` transport, & fault-injecting `MockAwsTransport`.
- `IxDE.Infra.Aws.Actuator`: ~10 audited EC2/S3/CostExplorer operations calling `IxDE.Infra`
  directly (per-region `ClientToken`, `< 8 h` & `>= 8 h` crash recovery, `Stop`-lane terminate
  at 0 budget, S3 `IxStore v10` CAS with `B2M16 == addr`, CostExplorer -> `E9 22` `InfraReceipt`).
-/
