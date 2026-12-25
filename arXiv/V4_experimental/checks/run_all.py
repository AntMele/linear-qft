"""Reproduce the finite checks for the two experimental depth results."""
from pathlib import Path
import subprocess
import sys


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run these checks without -O or PYTHONOPTIMIZE.")
    here = Path(__file__).resolve().parent
    earlier = here.parents[1] / "V3_experimental" / "checks" / "run_all.py"
    for appendix, script in (
        ("E", earlier),
        ("F", here / "check_logstar.py"),
        ("F, classical controller", here / "check_classical.py"),
    ):
        print(f"Appendix {appendix}", flush=True)
        subprocess.run([sys.executable, "-B", str(script)], check=True)
    print("All finite checks for Appendices E and F passed.")
