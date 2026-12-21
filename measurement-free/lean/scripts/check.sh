#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

# A newly added module must be in the audit even if no theorem imports it yet.
diff -u UnitaryQFT.lean <(
  find UnitaryQFT -type f -name '*.lean' |
    sed -e 's#/#.#g' -e 's/\.lean$//' -e 's/^/import /' |
    LC_ALL=C sort
)

lake build
lake env lean scripts/Audit.lean
lake env lean --run scripts/Replay.lean
lake env lean --run scripts/Smoke.lean
