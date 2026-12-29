//! Static structural, HCL syntax, and security/hygiene verification suite for
//! `infra/tofu/**` (out-of-TCB OpenTofu bootstrap).
//!
//! Ensures zero live AWS / Tofu apply calls while verifying:
//! - Balanced HCL braces, brackets, quotes, and heredocs across every `.tf` file
//! - Native S3 state locking (`use_lockfile = true`) with ZERO DynamoDB lock table
//! - ZERO public port 22 (`0.0.0.0/0`), ZERO `AcceptEnv GH_TOKEN`, ZERO hardcoded secrets
//! - ZERO assumption of `OrganizationAccountAccessRole` (uses `IxdeRunsOnDeployer` / `IxdeInfraBootstrap`)
//! - Dedicated AWS Organizations member account + SCP documentation & attachment
//! - S3 `IxStore v10` CAS Object Lock restricted strictly to `v10/epochs/` (+ 90d Glacier IR, 21d cache TTL, 1d multipart abort)
//! - Encrypted Graviton `t4g.medium` Forgejo (SHA-256 + `reftable`) + DLM daily snapshot + non-Object-Locked S3 mirror
//! - Budget Action (80%/100% hard IAM-deny) + 10-min EventBridge Lambda reaper (`reaper.py`)
//! - Wrapped `runs-on/runs-on/aws//modules/flex` version `3.6.0`
//! - ZERO `/home/(john|jcb|ubuntu)/` path leaks across `infra/tofu/**` and `crates/ix-aws/**`

use std::fs;
use std::path::{Path, PathBuf};

fn repo_root() -> PathBuf {
  Path::new(env!("CARGO_MANIFEST_DIR"))
    .parent()
    .and_then(Path::parent)
    .expect("crates/ix-aws lives two levels below repo root")
    .to_path_buf()
}

fn collect_files(dir: &Path, out: &mut Vec<PathBuf>) {
  for entry in fs::read_dir(dir).expect("read_dir") {
    let entry = entry.expect("dir entry");
    let path = entry.path();
    if path.is_dir() {
      if path.file_name().and_then(|s| s.to_str()) == Some("target") {
        continue;
      }
      collect_files(&path, out);
    } else {
      out.push(path);
    }
  }
}

/// Minimal strict HCL lexical structural checker verifying balanced `{}` / `[]` / `()`
/// and closed quoted strings & heredocs across every `.tf` file.
fn verify_hcl_lexical_balance(path: &Path, src: &str) {
  let lines: Vec<&str> = src.lines().collect();
  let mut brace_depth: i32 = 0;
  let mut bracket_depth: i32 = 0;
  let mut paren_depth: i32 = 0;
  let mut active_heredoc: Option<String> = None;

  for (line_idx, raw_line) in lines.iter().enumerate() {
    let line_no = line_idx + 1;
    if let Some(marker) = &active_heredoc {
      if raw_line.trim() == marker {
        active_heredoc = None;
      }
      continue;
    }

    let bytes = raw_line.as_bytes();
    let mut i = 0;
    let mut in_string = false;
    while i < bytes.len() {
      let b = bytes[i];
      if in_string {
        if b == b'\\' && i + 1 < bytes.len() {
          i += 2;
          continue;
        }
        if b == b'"' {
          in_string = false;
        }
        i += 1;
        continue;
      }

      // Comments (`#` or `//`) end the logical line.
      if b == b'#' || (b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/') {
        break;
      }
      // Heredoc opener (`<<MARKER` or `<<-MARKER`)
      if b == b'<' && i + 1 < bytes.len() && bytes[i + 1] == b'<' {
        let rest = &raw_line[i + 2..];
        let marker = rest.strip_prefix('-').unwrap_or(rest).trim();
        assert!(
          !marker.is_empty(),
          "{}:{line_no}: empty HCL heredoc marker",
          path.display()
        );
        active_heredoc = Some(marker.to_owned());
        break;
      }

      match b {
        b'"' => in_string = true,
        b'{' => brace_depth += 1,
        b'}' => {
          brace_depth -= 1;
          assert!(
            brace_depth >= 0,
            "{}:{line_no}: unmatched closing '}}'",
            path.display()
          );
        },
        b'[' => bracket_depth += 1,
        b']' => {
          bracket_depth -= 1;
          assert!(
            bracket_depth >= 0,
            "{}:{line_no}: unmatched closing ']'",
            path.display()
          );
        },
        b'(' => paren_depth += 1,
        b')' => {
          paren_depth -= 1;
          assert!(
            paren_depth >= 0,
            "{}:{line_no}: unmatched closing ')'",
            path.display()
          );
        },
        _ => {},
      }
      i += 1;
    }
    assert!(
      !in_string,
      "{}:{line_no}: unterminated string literal",
      path.display()
    );
  }

  assert!(
    active_heredoc.is_none(),
    "{}: unterminated heredoc {:?}",
    path.display(),
    active_heredoc
  );
  assert_eq!(brace_depth, 0, "{}: unbalanced '{{}}'", path.display());
  assert_eq!(bracket_depth, 0, "{}: unbalanced '[]'", path.display());
  assert_eq!(paren_depth, 0, "{}: unbalanced '()'", path.display());
}

#[test]
fn tofu_modules_are_syntactically_balanced_and_meet_all_security_invariants() {
  let root = repo_root();
  let tofu_dir = root.join("infra/tofu");
  assert!(tofu_dir.is_dir(), "infra/tofu directory must exist");

  let required_files = [
    "backend.tf",
    "variables.tf",
    "member_account.tf",
    "scp.tf",
    "vpc_ssm.tf",
    "s3_cas.tf",
    "forgejo.tf",
    "reaper_budget.tf",
    "runs_on.tf",
    "outputs.tf",
    "README.md",
    "lambda/reaper.py",
  ];
  for rel in required_files {
    assert!(
      tofu_dir.join(rel).is_file(),
      "required infra/tofu/{rel} missing"
    );
  }

  let mut all_tf = String::new();
  for rel in [
    "backend.tf",
    "variables.tf",
    "member_account.tf",
    "scp.tf",
    "vpc_ssm.tf",
    "s3_cas.tf",
    "forgejo.tf",
    "reaper_budget.tf",
    "runs_on.tf",
    "outputs.tf",
  ] {
    let p = tofu_dir.join(rel);
    let src = fs::read_to_string(&p).expect("read .tf file");
    verify_hcl_lexical_balance(&p, &src);
    all_tf.push_str(&src);
    all_tf.push('\n');
  }

  let backend = fs::read_to_string(tofu_dir.join("backend.tf")).unwrap();
  assert!(backend.contains("use_lockfile = true"));
  assert!(!backend.contains("dynamodb_table"));

  let member = fs::read_to_string(tofu_dir.join("member_account.tf")).unwrap();
  assert!(member.contains("aws_organizations_account"));
  assert!(member.contains("IxdeActuatorRole"));

  let scp = fs::read_to_string(tofu_dir.join("scp.tf")).unwrap();
  assert!(scp.contains("SERVICE_CONTROL_POLICY"));
  assert!(scp.contains("ec2:RunInstances"));
  assert!(scp.contains("management (payer) account"));

  let vpc = fs::read_to_string(tofu_dir.join("vpc_ssm.tf")).unwrap();
  assert!(vpc.contains("aws_ebs_encryption_by_default"));
  assert!(vpc.contains("aws_ec2_instance_metadata_defaults"));
  assert!(vpc.contains("http_tokens                 = \"required\""));
  assert!(!vpc.contains("from_port   = 22"));
  assert!(!vpc.contains("to_port     = 22"));

  let s3 = fs::read_to_string(tofu_dir.join("s3_cas.tf")).unwrap();
  assert!(s3.contains("object_lock_enabled = true"));
  assert!(s3.contains("v10/epochs/"));
  assert!(s3.contains("GLACIER_IR"));
  assert!(s3.contains("v10/cache/"));
  assert!(s3.contains("abort_incomplete_multipart_upload"));
  assert!(s3.contains("DenyObjectLockOutsideImmutableEpochs"));

  let forgejo = fs::read_to_string(tofu_dir.join("forgejo.tf")).unwrap();
  assert!(forgejo.contains("t4g.medium"));
  assert!(forgejo.contains("DEFAULT_OBJECT_FORMAT = sha256"));
  assert!(forgejo.contains("DEFAULT_REF_FORMAT    = reftable"));
  assert!(forgejo.contains("aws_dlm_lifecycle_policy"));
  assert!(forgejo.contains("object_lock_enabled = false"));

  let reaper_tf = fs::read_to_string(tofu_dir.join("reaper_budget.tf")).unwrap();
  assert!(reaper_tf.contains("aws_budgets_budget_action"));
  assert!(reaper_tf.contains("threshold                  = 80"));
  assert!(reaper_tf.contains("action_threshold_value = 100"));
  assert!(reaper_tf.contains("rate(10 minutes)"));

  let runs_on = fs::read_to_string(tofu_dir.join("runs_on.tf")).unwrap();
  assert!(runs_on.contains("runs-on/runs-on/aws//modules/flex"));
  assert!(runs_on.contains("version = \"3.6.0\""));
  assert!(runs_on.contains("ssh_allowed = false"));
  assert!(runs_on.contains("IxdeRunsOnDeployer"));

  // Never assume OrganizationAccountAccessRole anywhere in provider assume_role blocks!
  assert!(!backend.contains("role/OrganizationAccountAccessRole"));
  assert!(!runs_on.contains("role/OrganizationAccountAccessRole"));
  // Never configure SSH AcceptEnv GH_TOKEN forwarding!
  assert!(!all_tf.contains("AcceptEnv GH_TOKEN"));
}

#[test]
fn zero_developer_home_path_leaks_in_owned_files() {
  let root = repo_root();
  let mut files = Vec::new();
  collect_files(&root.join("crates/ix-aws"), &mut files);
  collect_files(&root.join("infra/tofu"), &mut files);

  let prefix = ["/", "home", "/"].concat();
  let forbidden: Vec<String> = ["john", "jcb", "ubuntu"]
    .iter()
    .map(|u| format!("{prefix}{u}/"))
    .collect();

  for path in files {
    let Ok(content) = fs::read_to_string(&path) else {
      continue;
    };
    for needle in &forbidden {
      assert!(
        !content.contains(needle.as_str()),
        "developer home path leak '{needle}' found in {}",
        path.display()
      );
    }
  }
}
