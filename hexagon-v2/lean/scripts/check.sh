#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

lake build
lake env lean scripts/Audit.lean
lake env lean --run scripts/Replay.lean
lake env lean --run scripts/Example.lean
echo "All Hexagon v2 Lean checks passed."
