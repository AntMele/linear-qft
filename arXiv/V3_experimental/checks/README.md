# Finite checks for Appendix E

Run `python3 -B arXiv/V3_experimental/checks/run_all.py` from the repository root with Python 3.10 or later, NumPy and assertions enabled. [Recorded results](results.txt)

| Script | What it checks |
| --- | --- |
| [audit.py](audit.py) | The five block layers, short final blocks, the shift and phase randomization with a reference, and the commutator estimate |
| [audit_rot.py](audit_rot.py) | Deferred readout on entangled inputs, Fourier measurements, injection outcomes, the splitting of repeated requests and the amplified rotation circuit |
| [schedule.py](schedule.py) | Adaptive demand, register deadlines, simultaneous injections, Hamming weights and the two-word calculation of phase gradients |

The schedules include deliberately forced stops to check the worst-case resource limits. Their frequencies do not estimate the physical failure probability. [Appendix E](../paper/v3_QFT_A.pdf#page=22) gives the general bounds.
