"""Run each finite check in a fresh interpreter, with assertions enabled."""

import os
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent
CHECKS = (
    "blocks",
    "overlap",
    "signed_projection",
    "phase_splitting",
    "decoder",
    "spectrum",
    "labels",
    "autocorrelation",
    "tcount",
)


def main():
    env = os.environ.copy()
    env.pop("PYTHONOPTIMIZE", None)
    for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
        env[name] = "1"

    for i, name in enumerate(CHECKS, start=1):
        script = HERE / f"check_{name}.py"
        print(f"\n[{i}/{len(CHECKS)}] {script.name}", flush=True)
        subprocess.run([sys.executable, "-B", str(script)], env=env, check=True)
    print(f"\nAll {len(CHECKS)} checks passed.")


if __name__ == "__main__":
    main()
