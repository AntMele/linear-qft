#!/usr/bin/env bash
# Build and verify both Lean projects for the adaptive QFT.
set -euo pipefail
cd "$(dirname "$0")"

for tool in elan python3 git curl tar; do
  if ! command -v "$tool" >/dev/null 2>&1; then
    echo "Missing $tool. See the prerequisites in README.md." >&2
    exit 1
  fi
done

# Read each project's pin after changing directories. Leave the user's
# default Lean version and any directory overrides unchanged.
run_pinned() {
  elan run --install "$(<lean-toolchain)" "$@"
}

(
  cd adaptive
  echo "[1/2] Theorem I.1, axiom audit and kernel replay ($(<lean-toolchain))"
  run_pinned lake exe cache get
  run_pinned ./scripts/check.sh
)
(
  cd adaptive/prove2me
  echo "[2/2] Section V Clifford+T compilation and axiom audit ($(<lean-toolchain))"
  python3 prepare.py
  run_pinned lake exe cache get
  run_pinned lake build
)

echo "All adaptive QFT checks passed."
