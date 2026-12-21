# Proof map

[Verification status](README.md) · [Manuscript](../paper/measurement-free-qft.pdf) · [Audit](scripts/Audit.lean)

All names below are in the `UnitaryQFT` namespace.

| Result | Lean statement |
| --- | --- |
| Verified gate and space bounds for the QFT and controlled QFT | [`FiniteWidth.space_upper` and `space_exponential`](UnitaryQFT/Synthesis/Space.lean) |
| Subquadratic gate count | [`FiniteWidth.subquadratic` and `subquadratic_exponential`](UnitaryQFT/Synthesis/Subquadratic.lean) |
| Linear binary decoder and coherent erasure | [`Voting.physical_linear` and `Readout.linear_physical`](UnitaryQFT/Synthesis/LinearReadout.lean) |
| Fixed-degree cyclic checks with linear arithmetic cost | [`Product.Cyclic.Fixed.fixed_rate`](UnitaryQFT/Product/FixedChecks.lean) |
| Linear gate bound assuming the two local phase estimates | [`Product.Cyclic.Fixed.bounds_of_local`](UnitaryQFT/Product/FixedUpper.lean) |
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

A separate construction gives [`FiniteWidth.subquadratic_exponential`](UnitaryQFT/Synthesis/Subquadratic.lean). For both transforms at error $2^{-n}$ it bounds the gates and auxiliary qubits by $C 3^{\lceil\log_2 n\rceil}$. The constant is independent of $n$. This construction uses more auxiliary qubits than the preceding one.

1. [`Arithmetic.product`](UnitaryQFT/Arithmetic/Phase.lean) computes $xy$, applies the phase gradient and uncomputes the product. A single calibration at the end gives joint error at most $2^{-s}$ on $s$-bit inputs.
2. [Karatsuba multiplication](UnitaryQFT/Arithmetic/Karatsuba.lean) uses three products at half the width. [Correlating the gradient](UnitaryQFT/Arithmetic/Correlation.lean) cancels the terms linear in the centered error, and [iteration](UnitaryQFT/Arithmetic/Precision.lean) gives the required precision.

### Where the linear gate bound is conditional

[`Product.Cyclic.Fixed.bounds_of_local`](UnitaryQFT/Product/FixedUpper.lean) proves [`CircuitBounds`](UnitaryQFT/Synthesis/ShortBounds.lean) under one explicit hypothesis, `LocalPhases`. The conclusion is $O(n+m)$ gates and $O(b)$ auxiliary qubits for both transforms, hence $O(n)$ gates and space at error $2^{-n}$. The hypothesis consists of two [circuit estimates](UnitaryQFT/Product/FixedTrial.lean) in Appendix G. Both require linear cost and exponentially small error for all sufficiently large widths.

* **Masked array.** `Masked` requires the diagonal amplitudes of the circuit after the change of modulus to agree with the desired phase times a residual close to one, up to the allowed error. We need bounds on the Fourier tails of that same residual in each argument.
* **Phase correction.** `Correction` requires a circuit for the remaining small phase in Section G.6. [`chunk_wiring`](UnitaryQFT/Product/ChunkWiring.lean) already proves the decomposition into the selected chunk pairs and that remainder.

Given these estimates, [`assemble`](UnitaryQFT/Product/FixedTrial.lean) combines the two circuits with the cyclic checks. [`linear_trials` and `product_of_local`](UnitaryQFT/Product/FixedUpper.lean) account for the [array dimensions](UnitaryQFT/Product/DyadicSizes.lean), [arithmetic](UnitaryQFT/Product/FixedCostRate.lean) and [calibration](UnitaryQFT/Product/Calibrate.lean). This gives $\exp(2\pi ixy/2^s)$ on $s$-bit inputs with joint error at most $2^{-s}$ and linear cost at every width. [`circuit_bounds_of_product`](UnitaryQFT/Synthesis/LinearReadout.lean) then gives the QFT and controlled QFT.

### What is already proved for the checks and masks

* **Cyclic checks.** [`Fixed.fixed_rate`](UnitaryQFT/Product/FixedChecks.lean) proves that for all sufficiently large $s$ one can choose an array of $400s\le N<800s$ bits and test pairs of labels of combined weight at most $cN$ for a fixed $c>0$. The two [arithmetic maps](UnitaryQFT/Product/ModularLayers.lean) each cost $O(N)$. This uses the [CSLib Frontier graph theorem](UnitaryQFT/Frontier/), a [decomposition into matchings](UnitaryQFT/Product/BaseDecompose.lean), [converse mixing](UnitaryQFT/Product/Converse.lean) and [the lifted graphs at the required sizes](UnitaryQFT/Product/DyadicLift.lean). The degree is fixed before choosing $s$. This is an existence proof and does not establish a fast algorithm for finding the graphs.
* **First mask.** [`Product.Residual.physical_mask`](UnitaryQFT/Synthesis/PhysicalMask.lean) uses [the voting decoder](UnitaryQFT/Synthesis/SeedVoting.lean) for the same family as the [Fourier tail and uniform error estimates](UnitaryQFT/Product/ResidualFirst.lean). For sufficiently large $k$, translating the mask, reversing the translation, recovering the candidate error bits and [testing whether to accept the transcript](UnitaryQFT/Synthesis/TranscriptCutoff.lean) each take $O(km)$ gates. Here $m$ is the number of bits in each word. The test [counts the candidate errors](UnitaryQFT/Encoding/Population.lean) and compares the count with the cutoff. The theorem gives individual circuit bounds for these operations.
* **Second mask.** [Autocorrelation](UnitaryQFT/Product/Autocorrelation.lean) turns squared Fourier amplitudes into nonnegative coefficients. [`Product.Residual.combine`](UnitaryQFT/Product/ResidualShift.lean) bounds the tail of a bit phase multiplied by two shifted mask factors. [`Product.Residual.second_tails`](UnitaryQFT/Product/ResidualTail.lean) gives the two tails after correlation, assuming the indicated estimates on the input.

### From binary decoding to the QFT

* **Appendix F.** [`Voting.physical_linear`](UnitaryQFT/Synthesis/LinearReadout.lean) gives a systematic code of length at most $4k$ with $O(k)$ gates for both encoding and decoding. The [group construction](UnitaryQFT/Decoder/GridGroups.lean) combines the forward pass with [reconstruction](UnitaryQFT/Decoder/Reassign.lean). Both operate on the retained records. For independent flip probabilities at most $2^{-48}$ the probability of failure for any message is at most $k^{-5}$. The theorem assumes $k\ge 2$ and $\lceil\log_2\lceil\log_2 k\rceil\rceil\ge 20$.
* **Appendix I.** The [encoder and its transpose](UnitaryQFT/Encoding/ReadoutPhysical.lean) cost $O(kq)$ for $k$ labels of $q$ bits each. We [scan](UnitaryQFT/Encoding/ReadoutScan.lean) the $q$ bit positions with one binary decoding call per position, including the cost of updating carries. The [inverse transform layer](UnitaryQFT/Synthesis/InverseLayer.lean) keeps 28 diagonals.
* **Erasure.** We compute the estimates, XOR them into the input and reverse the computation. [The overlap matrix](UnitaryQFT/Synthesis/LabelTest.lean) is diagonal because the Fourier states are orthogonal. For the dyadic parameters $2kq=2^p$ and sufficiently large $p$, [`Readout.linear_physical`](UnitaryQFT/Synthesis/LinearReadout.lean) proves an error of at most $1/12$ on the labeled subspace, including the work registers, using $O(kq)$ gates. This proof has no circuit hypotheses.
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
| Appendices F–I | [Transition law](UnitaryQFT/Subword/Estimate.lean), [recovery given the binary decoder guarantee](UnitaryQFT/Subword/Recovery.lean), and [subword overlap estimates](UnitaryQFT/Subword/Overlap.lean) | Implement both local phases and combine the resulting short product-phase circuits with the subword construction. |
| Appendices E and K–M | [Ideal Taylor correction](UnitaryQFT/Quantum/Ideal.lean), [inverse series](UnitaryQFT/Inverse/Power.lean), [rounding and cutoff bounds](UnitaryQFT/Inverse/Cutoff.lean), and [inverse overlap](UnitaryQFT/Inverse/Normalize.lean) | Implement the coefficient choices, routing, small phases and all three normalization factors at linear total cost. |
| Theorem I.1 | The linear quantum upper bound follows from the two local phase estimates | Construct a deterministic generator for the full gate list and verify the claimed classical bit complexity. |

The encoder for Appendix J uses the [shared graph construction](../../adaptive/LinearQFT/Expanders/) in place of the particular construction in Appendix J. Its existence and linear addition counts do not give the running time of a program that lists all the gates.
