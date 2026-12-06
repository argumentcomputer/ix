# Shared resource-cap runner helper sourced by Tools/box/*.sh.
# Override RUN_PREFIX explicitly, or tune MEM_MAX / CPUS / USE_SYSTEMD_RUN.
run_capped() {
  if [ -n "${RUN_PREFIX:-}" ]; then
    # shellcheck disable=SC2086
    $RUN_PREFIX "$@"
    return $?
  fi
  local cmd=("nice" "-n" "10")
  if [ "${USE_SYSTEMD_RUN:-auto}" != "0" ] && command -v systemd-run >/dev/null 2>&1 \
      && systemd-run --user --scope -q true 2>/dev/null; then
    cmd+=("systemd-run" "--user" "--scope" "-q" "-p" "MemoryMax=${MEM_MAX:-64G}" "-p" "MemorySwapMax=0")
  fi
  if [ -n "${CPUS:-}" ] && command -v taskset >/dev/null 2>&1; then
    cmd+=("taskset" "-c" "$CPUS")
  fi
  "${cmd[@]}" "$@"
}
