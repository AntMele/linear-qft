# Finite checks for the experimental depth results

Run `python3 -B arXiv/V4_experimental/checks/run_all.py` from the repository root with Python 3.10 or later and NumPy. The [runner](run_all.py) first runs the [V3 checks for Appendix E](../../V3_experimental/checks/) and then the [V4 checks for Appendix F](check_logstar.py). It exits on the first failure. [Recorded results](results.txt)

| Part of the proof | Checks |
| --- | --- |
| [F.1](../paper/v4_QFT_A.pdf#page=28) | The signs of the cyclic Bell corrections and their propagation through signed additions. A two-gate test contracts the later projections first with an entangled reference. |
| [F.2](../paper/v4_QFT_A.pdf#page=29) | Dephasing with a reference, the transposed sum circuit, the carries and the decoder on three successive lists. |
| [F.3](../paper/v4_QFT_A.pdf#page=31) | Measurement-based fanout, odd-index rescaling, the equality projection, the Fourier tests and their inverses on superpositions. |
| [F.4](../paper/v4_QFT_A.pdf#page=32) | Prefix carries including overflow and the reduction of many words to two, with and without truncation. |
| [F.5](../paper/v4_QFT_A.pdf#page=33) | Digit grouping, rounding and the number of pieces reserved for each set of angles. |

The decoder test deliberately injects errors. It checks recovery on the sampled instances, independently of the probabilistic existence proof for the matrices. These finite checks cannot establish the asymptotic bounds, certify the tail estimates or verify the external circuit theorem.

[Draft and scope of Lean verification](../)
