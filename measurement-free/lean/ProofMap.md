# Proof map

[Verification status](README.md) · [Manuscript](../paper/measurement-free-qft.pdf) · [Audit](scripts/Audit.lean)

All names below are in the `UnitaryQFT` namespace.

| Result | Lean statement |
| --- | --- |
| Verified gate and space bounds for the QFT and controlled QFT | [`FiniteWidth.space_upper` and `space_exponential`](UnitaryQFT/Synthesis/Space.lean) |
| Linear gate bound under two circuit assumptions | [`circuit_bounds_of_passes`](UnitaryQFT/Synthesis/Compressed.lean) |
| Diamond-norm error for the ideal channel | [`Dyadic.ideal_arbitrary`](UnitaryQFT/Paper/Accuracy.lean) |

## 1. Accuracy with ideal operations

The theorem `Dyadic.ideal_arbitrary` uses an explicit circuit on $P$ qubits, where $P$ is a power of two. It pads the low bits of the input with zeros and discards the high bits of the output. For the exact QFT these output bits form a product of plus states. The same padding and discarding cannot increase the error of the approximate circuit.

| Step | What is checked | Proof |
| --- | --- | --- |
| Padding | The exact action on the padded input and contraction of the diamond distance | [PaddedIdeal](UnitaryQFT/Quantum/PaddedIdeal.lean) |
| Parameters | For $P=2^p$ and $p\ge16$, explicit word widths and series cutoffs give joint and diamond errors at most $2^{-\lfloor P/4\rfloor}$ | [WordSize](UnitaryQFT/Paper/WordSize.lean) |
| Comparison layers | The ordered and reordered circuits, their normalized trace overlap $(1-\Delta)^k$, and the XOR checks, with $2(k+1)$ words | [Packing](UnitaryQFT/Fourier/Packing.lean) · [Comparisons](UnitaryQFT/Fourier/Comparisons.lean) |
| Shift average | The average gives a scalar multiple of the QFT for an arbitrary input matrix | [Average](UnitaryQFT/Fourier/Average.lean) · [Retained](UnitaryQFT/Fourier/Retained.lean) |
| Omitted phases | Boolean expansion, coefficient budget, Taylor remainder and realization with ideal operations | [BitExpansion](UnitaryQFT/Quantum/BitExpansion.lean) · [TaylorRate](UnitaryQFT/Quantum/TaylorRate.lean) · [Ideal](UnitaryQFT/Quantum/Ideal.lean) |
| Removing the scalar | Cubic amplification, calibration and conversion of joint error into diamond distance | [Amplification](UnitaryQFT/Quantum/Amplification.lean) · [Calibration](UnitaryQFT/Quantum/Calibration.lean) · [Coherent](UnitaryQFT/Quantum/Coherent.lean) |

The ideal circuit uses the exact value of the overlap for its calibration. The comparison construction with smaller registers targets a fixed overlap $(63/64)^3$.

## 2. Finite-gate resource bounds

[`Implements`](UnitaryQFT/Paper/Statement.lean) requires one measurement-free circuit with both error bounds. It counts persistent work registers and the maximum temporary workspace together. [`Alphabet`](UnitaryQFT/Circuit/Alphabet.lean) records both costs for the exact Hadamard, $T$, CNOT alphabet. The proof expands each permitted eighth-turn rotation or bit flip into at most nine gates without additional workspace.

The **unconditional** results [`gate_lower`](UnitaryQFT/Bounds/Lower.lean) and [`controlled_gate_lower`](UnitaryQFT/Bounds/ControlledLower.lean) test the all-zero data input. For the controlled transform the control starts in one.

### Unconditional gate and space estimates

Let $m=\lceil\log_2(1/\varepsilon)\rceil$ and $b=m+\lceil\log_2(2n)\rceil$. The proof of [`FiniteWidth.space_upper`](UnitaryQFT/Synthesis/Space.lean) gives both transforms with $O((n+m)b)$ gates and $O(b)$ auxiliary qubits. At error $2^{-n}$, `space_exponential` gives $O(n^2)$ gates and $O(n)$ auxiliary qubits. These results have no circuit hypotheses.

1. In [Space](UnitaryQFT/Synthesis/Space.lean), we reuse a short circuit on overlapping blocks of $O(b)$ qubits. We count the final permutation, the control of each gate and all work qubits. [Reduction](UnitaryQFT/Reduction.lean) bounds the accumulated error and the number of calls.
2. In [FullTransform](UnitaryQFT/Synthesis/FullTransform.lean), we implement a $p$-qubit QFT to joint error $2^{-p}$ with $O(p^2)$ gates and $O(p)$ work qubits. We retain all $p$ diagonals. The only approximation is in preparing and unpreparing a phase-gradient register.
3. In [FullGradient](UnitaryQFT/Synthesis/FullGradient.lean), a single controlled subtraction per stage applies all the phases for that stage. Every stage uses the same gradient register.

### Where the linear gate bound is conditional

[`circuit_bounds_of_passes`](UnitaryQFT/Synthesis/Compressed.lean) proves [`CircuitBounds`](UnitaryQFT/Synthesis/ShortBounds.lean) from the two hypotheses below. This gives one constant independent of $n$ and $\varepsilon$ for the gate and space bounds of both transforms. The separate specialization at $2^{-n}$ uses at most $Cn$ gates and $Cn$ auxiliary qubits.

| Hypothesis | What Lean checks | What remains to prove |
| --- | --- | --- |
| [`CompressedPasses`](UnitaryQFT/Synthesis/Compressed.lean) | Correctness of the [record representation](UnitaryQFT/Decoder/VoteRecords.lean) and [syndrome updates](UnitaryQFT/Decoder/VoteSyndrome.lean), composition of the [two passes](UnitaryQFT/Decoder/VotePasses.lean) and [summation of their costs](UnitaryQFT/Decoder/VoteBudget.lean) | Construct the two local circuits of Appendix F within the per-scale bounds, including comparing and routing records between colors and reassigning them in the backward pass. |
| A family of [`Product.Trial`](UnitaryQFT/Product/Cyclic.lean) witnesses | The [reversible average](UnitaryQFT/Product/Average.lean), [Fourier projections](UnitaryQFT/Product/Spectrum.lean), [recursive checks](UnitaryQFT/Product/Recursive.lean), [shears](UnitaryQFT/Product/Shear.lean), [chunk decomposition](UnitaryQFT/Product/Chunks.lean), [calibration and padding](UnitaryQFT/Product/Calibrate.lean) | Supply the graphs and incidence and weight estimates of Appendix H, the Fourier tail estimates in Appendix G, and linear-cost circuits for the core, address arithmetic and small phase corrections. |

A more general result is [`circuit_bounds_of_groups`](UnitaryQFT/Synthesis/CircuitBounds.lean) with a suitable linear-size group decoder and [`ProductPhaseBound`](UnitaryQFT/Synthesis/Direct.lean). The latter asks for joint error at most $2^{-s}$ in applying $\exp(2\pi ixy/2^s)$ on two $s$-bit words using $O(s)$ gates and work qubits.

We also checked the cost of the same reduction with more expensive circuits. With the linear product phase alone, [`FiniteWidth.of_product`](UnitaryQFT/Synthesis/FiniteWidth.lean) gives an extra factor of $1+\lceil\log_2\lceil\log_2 b\rceil\rceil$ in the two resource bounds, with the factor taken to be one for $b=1$. Substituting [quadratic multiplication](UnitaryQFT/Product/Schoolbook.lean) gives [unconditional bounds](UnitaryQFT/Synthesis/DirectCost.lean) of $O((n+m)b)$ gates and $O(b^2)$ work qubits on this route. The separate direct circuit above gives the sharper space bound.

### From binary decoding to the QFT

* **Appendix F.** [`Voting.physical_direct`](UnitaryQFT/Decoder/VoteCircuit.lean) gives a systematic encoder of length at most $4k$ using $O(k)$ gates. With independent flip probabilities at most $2^{-48}$ the probability of failure for any message is at most $k^{-5}$. Its decoder scans all positions at every voting scale and uses $O(k\log\log k)$ gates.
* **Appendix I.** The [encoder and its transpose](UnitaryQFT/Encoding/ReadoutPhysical.lean) cost $O(kq)$ for $k$ labels of $q$ bits each. We [scan](UnitaryQFT/Encoding/ReadoutScan.lean) the $q$ bit positions with one binary decoding call per position, including the cost of updating carries. The [inverse transform layer](UnitaryQFT/Synthesis/InverseLayer.lean) keeps 28 diagonals.
* **Erasure.** We compute the estimates, XOR them into the input and reverse the computation. [The overlap matrix](UnitaryQFT/Synthesis/LabelTest.lean) is diagonal because the Fourier states are orthogonal. For the dyadic parameters $2kq=2^p$ and sufficiently large $p$, [`Readout.physical_erasure`](UnitaryQFT/Synthesis/PhysicalErase.lean) proves an error of at most $1/12$ on the labeled subspace, including the work registers, using $O(kq\log\log k)$ gates. This proof has no circuit hypotheses.
* **Assembly.** [The two layers](UnitaryQFT/Synthesis/LabelBounds.lean) give normalized trace overlap at least $9/10$ with the exact transform under the stated phase and erasure bounds. The [direct reduction](UnitaryQFT/Synthesis/FullTwirl.lean) uses two product phases on the full short register to implement the shift average. Choosing the scalar separately for each size does not establish a time bound for generating the circuit.

### Construction with smaller registers

For the **conditional** results `Dyadic.finite_upper` and `Dyadic.finite_exponential`, one can read the proof from the final circuit back to the remaining hypothesis.

| Step | What is checked | Proof |
| --- | --- | --- |
| Both transforms | Explicit costs and accuracy, including one extra scratch qubit for controlling gates | [Statement](UnitaryQFT/Paper/Statement.lean) · [Controlled](UnitaryQFT/Circuit/Controlled.lean) |
| Arbitrary input size | Number and width of overlapping calls, truncation, reuse of workspace, and output permutation | [Reduction](UnitaryQFT/Reduction.lean) · [Overlap](UnitaryQFT/Circuit/Overlap.lean) · [Routing](UnitaryQFT/Circuit/Routing.lean) |
| Short transform | Gate count for rescaling and amplification using two forward calls and one inverse | [Main](UnitaryQFT/Main.lean) · [Amplify](UnitaryQFT/Circuit/Amplify.lean) |
| Required overlap | The truncated inverse series normalizes the comparison loss. A bound on the error of the implemented block implies the required trace estimate | [Normalize](UnitaryQFT/Inverse/Normalize.lean) · [Construction](UnitaryQFT/Paper/Construction.lean) |

The premise on this route is [`Dyadic.FiniteImplementation K G`](UnitaryQFT/Paper/Accuracy.lean). For the prescribed parameters and $K(\ell+1)\le P$, [`Realization`](UnitaryQFT/Paper/Construction.lean) requires a unitary $U$ whose zero block approximates the normalized comparison block, and a circuit $S$ whose zero block approximates the corrected average built from $U$. Both errors must be at most $2^{-\ell}$. The circuit $S$ must use at most $GP$ gates in the intermediate alphabet, $GP$ persistent work bits and $GP$ scratch bits. The zero block is the matrix obtained by initializing and projecting the work registers onto zero.

## 3. Further steps in the construction with smaller registers

| Manuscript | Proved in Lean | Still needed |
| --- | --- | --- |
| Appendices D and J | [Signed cancellation and product-phase error](UnitaryQFT/Phases/Product.lean), [linear-size encoders](UnitaryQFT/Phases/Encoder.lean), [distance and cutoff bounds](UnitaryQFT/Phases/Construction.lean), and [pivot identities](UnitaryQFT/Phases/Pivots.lean) | The [implementation](UnitaryQFT/Synthesis/Finite.lean) still requires the local product phases and a linear cost bound for sampling. [Selector generation](UnitaryQFT/Encoding/SelectorBound.lean) reduces the latter to the cost of processing the requests. |
| Appendices F–I | [Transition law](UnitaryQFT/Subword/Estimate.lean), [recovery given the binary decoder guarantee](UnitaryQFT/Subword/Recovery.lean), and [subword overlap estimates](UnitaryQFT/Subword/Overlap.lean) | Implement the group decoder at linear cost and assemble the cyclic checks and short product-phase circuits with the stated gate and workspace bounds. |
| Appendices E and K–M | [Ideal Taylor correction](UnitaryQFT/Quantum/Ideal.lean), [inverse series](UnitaryQFT/Inverse/Power.lean), [rounding and cutoff bounds](UnitaryQFT/Inverse/Cutoff.lean), and [inverse overlap](UnitaryQFT/Inverse/Normalize.lean) | Implement the coefficient choices, routing, small phases and all three normalization factors at linear total cost. |
| Theorem I.1 | Two conditional proofs of the quantum bounds | Construct a deterministic generator for the full gate list and verify the claimed classical bit complexity. |

The encoder for Appendix J uses the [shared graph construction](../../adaptive/LinearQFT/Expanders/) in place of the particular construction in Appendix J. Its existence and linear addition counts do not give the running time of a program that lists all the gates.
