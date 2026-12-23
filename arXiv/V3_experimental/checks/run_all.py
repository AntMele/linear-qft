"""Run the finite checks for Section VI and Appendix E with assertions enabled."""
from pathlib import Path
import subprocess
import sys


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run these checks without -O or PYTHONOPTIMIZE.")
    here = Path(__file__).resolve().parent
    for script in ("audit.py", "audit_rot.py", "schedule.py"):
        subprocess.run([sys.executable, "-B", str(here / script)], check=True)
