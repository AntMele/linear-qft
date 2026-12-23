"""Run the finite checks. Requires Python 3 and NumPy."""
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent
MAIN = ("arithmetic", "reader", "preparation", "checker", "intervals", "double",
        "whole", "combined", "decoder", "depth", "parallel")
SUPPLEMENT = ("generation", "overlap")
UNIFIED = ("uniform_depth", "witness_weight", "blocked_overlap",
           "orbit_rows", "preprocessing", "lower_bounds")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("The tests require assertions to be enabled.")
    for name in MAIN + SUPPLEMENT + UNIFIED:
        print(f"\n--- {name}.py ---", flush=True)
        subprocess.run([sys.executable, "-B", str(HERE / (name + ".py"))], check=True)
    print("\nAll finite checks passed.")
