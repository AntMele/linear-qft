# Finite checks for the experimental depth results

Run `python3 -B arXiv/V4_experimental/checks/run_all.py` from the repository root with Python 3.10 or later and NumPy. The [runner](run_all.py) first runs the [V3 checks for Appendix E](../../V3_experimental/checks/) and then the V4 checks for [the quantum circuit](check_logstar.py) and [the classical controller](check_classical.py) in Appendix F. It exits on the first failure. [Recorded results](results.txt)

| Part of the proof | Checks |
| --- | --- |
| [F.1](../paper/v4_QFT_A.pdf#page=28) | The signs of the cyclic Bell corrections and their propagation through signed additions. A two-gate test contracts the later projections first with an entangled reference. |
| [F.2](../paper/v4_QFT_A.pdf#page=29) | Dephasing with a reference, the transposed sum circuit, the measurement signs, the carries and the decoder on four successive lists. |
| [F.3](../paper/v4_QFT_A.pdf#page=31) | Measurement-based fanout, odd-index rescaling, the equality projection, the Fourier tests and their inverses on superpositions. |
| [F.4](../paper/v4_QFT_A.pdf#page=32) | Prefix carries including overflow and the reduction of many words to two, with and without truncation. |
| [F.5](../paper/v4_QFT_A.pdf#page=33) | Digit grouping, rounding and the number of pieces reserved for each set of angles. |
| [F.6](../paper/v4_QFT_A.pdf#page=34) | Stable radix sorting with ties, equal group sizes, the decoder’s incremental updates, Boolean gate encoding and Pauli propagation through Clifford gates. |

The reference decoder recomputes the mismatch counts for all bits after each flip. The [incremental decoder](check_classical.py) maintains a list of eligible bits and updates only the affected sums. The tests inject errors in the readout and also supply arbitrary syndromes and deliberately repeated partitions. With $m$ indices, $r$ sums and $d$ permutations, they check that even a failed decoding uses at most $r$ flips and visits at most $d^2m$ entries during those updates.

The small examples use illustrative constants and fixed seeds. They test identities and implementations. The asymptotic bounds and failure probabilities rely on the written proofs. The tests do not verify the external circuit theorem or implement its full compiler.

[Draft and scope of Lean verification](../)
