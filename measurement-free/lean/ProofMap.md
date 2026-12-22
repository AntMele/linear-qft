# Proof map

[Verification status](README.md) · [Manuscript](../paper/measurement-free-qft.pdf) · [Audit](scripts/Audit.lean)

All names below are in the `UnitaryQFT` namespace.

| Result | Lean statement |
| --- | --- |
| Optimal gate count for $n\ge4$ and $0<\varepsilon<1$ | [`optimal_precision`, `precision_lower` and `precision_joint_lower`](UnitaryQFT/Precision/LowerBound.lean) |
| Linear gate count, auxiliary qubits and both error criteria | [`linear_gate_bound` and `optimal_exponential`](UnitaryQFT/Paper/Linear.lean) |
| Optimal expected $T$-count with adaptive measurements | [Theorem I.2](UnitaryQFT/TCount/Optimal.lean) · [Proof by step](UnitaryQFT/TCount/) |
| Executable gate lists, both error bounds and output length | [`Preprocessing.Generate.uniform` and `streams`](UnitaryQFT/Classical/Uniform.lean) |
| Alternative construction with linear workspace | [`FiniteWidth.space_upper` and `space_exponential`](UnitaryQFT/Synthesis/Space.lean) |
| Subquadratic gate count | [`FiniteWidth.subquadratic` and `subquadratic_exponential`](UnitaryQFT/Synthesis/Subquadratic.lean) |
| Linear binary decoder and coherent erasure | [`Voting.physical_linear` and `Readout.linear_physical`](UnitaryQFT/Synthesis/LinearReadout.lean) |
| Fixed-degree cyclic checks with linear arithmetic cost | [`Product.Cyclic.Fixed.fixed_rate`](UnitaryQFT/Product/FixedChecks.lean) |
| Circuit and tail estimates for both masks | [`Product.Cyclic.Fixed.transcript`](UnitaryQFT/Product/BandMask.lean) |
| Linear circuit for selecting Taylor terms | [`Product.Cyclic.Fixed.linear_selection`](UnitaryQFT/Product/DigitLinear.lean) |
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

### Precision lower bound (Appendix N)

For $n\ge4$ and $0<\varepsilon<1$, [the two estimates](UnitaryQFT/Precision/LowerBound.lean) apply separately. For diamond error at most $\varepsilon$ after discarding the work register, $g\ge n+\log_2(1/\varepsilon)-5$. For joint operator error at most $\varepsilon/2$, $g\ge n+2\log_2(1/\varepsilon)-4$. Both estimates hold for the controlled QFT.

1. [Two inputs](UnitaryQFT/Precision/Tests.lean) suffice. The zero data input forces a mark on every data wire. The input $2^{n-4}$ fixes the [ideal phase of the last bit](UnitaryQFT/Precision/Fourier.lean). [The test on that bit](UnitaryQFT/Precision/Probe.lean) fails with probability at most $\varepsilon/2$ or $\varepsilon^2/4$, respectively.
2. [The gate list](UnitaryQFT/Precision/Transport.lean) records which wires can change. [Propagating the observable backwards](UnitaryQFT/Precision/Propagation.lean) pairs successive $T$ gates on the same wire until a Hadamard or a CNOT target intervenes. [Counting the remaining factors](UnitaryQFT/Precision/Marks.lean) gives $2k+n\le g+1$.
3. [The two evaluations](UnitaryQFT/Precision/Statistic.lean) use opposite signs of $\sqrt2$. [An integer norm](UnitaryQFT/Precision/Norm.lean) bounds the failure probability below by $1/(32\cdot4^k)$. Taking logarithms gives both bounds.

The theorem `optimal_precision` combines these lower bounds with the gate upper bound. It quantifies over every finite work register, with no bound on its size.

**Why four qubits?** [The exactness theorems](UnitaryQFT/Precision/Threshold.lean) show that the QFT and its controlled version admit zero error precisely for $n\le3$. At these widths, [the textbook circuit](UnitaryQFT/Precision/Small.lean) uses only Hadamards and controlled powers of $T$, and the scratch qubits return to zero.

### Expected T-count (Appendix O)

[Theorem I.2](UnitaryQFT/TCount/Optimal.lean) combines the unitary upper bound with a lower bound for [adaptive protocols](UnitaryQFT/TCount/Protocol.lean). Write $\bar t$ for the [expected number of $T$ gates](UnitaryQFT/TCount/Expectation.lean) averaged over a uniform basis input. The [two main estimates](UnitaryQFT/TCount/Average.lean) are $n\le16\bar t+66$ and $\log_2(1/\varepsilon)\le96\bar t+4$. The [four-qubit test](UnitaryQFT/TCount/Finite.lean) gives $\bar t\ge 2^{-n}/624$ for $n\ge4$. For $4\le n\le66$ this absorbs the additive constants. See the [proof by step](UnitaryQFT/TCount/) for the Pauli estimates, the integer norm and the finite calculation.

### Linear gate count

Let $m=\lceil\log_2(1/\varepsilon)\rceil$ and $b=m+\lceil\log_2(2n)\rceil$. [`linear_gate_bound`](UnitaryQFT/Paper/Linear.lean) proves that a single constant $C$ suffices for $C(n+m)$ gates and $Cb$ auxiliary qubits for either transform. At $\varepsilon=2^{-n}$, [`optimal_exponential`](UnitaryQFT/Paper/Linear.lean) gives $n\le g\le Cn$ and $O(n)$ auxiliary qubits. [`optimal_rate`](UnitaryQFT/Paper/Linear.lean) proves the same bounds at error $2^{-cn}$ for any fixed $c>0$, with a constant that may depend on $c$.

The [reduction](UnitaryQFT/Product/FixedUpper.lean) uses two estimates at sufficiently large widths $s$. [`local_phases`](UnitaryQFT/Product/DigitLinear.lean) proves both estimates without hypotheses.

1. **Masking (Appendix G).** [`transcript`](UnitaryQFT/Product/BandMask.lean) combines the [circuit for the accepted amplitudes](UnitaryQFT/Product/Accept.lean) with the [simultaneous Fourier tail and uniform error bounds](UnitaryQFT/Product/SecondAxisJoint.lean). The circuit and estimates use the same family of masks. Choosing the budget in $y$ first lets us vary the budget in $x$ without changing the exponential rate for $y$.
2. **Taylor sampling (Appendix K).** [`linear_selection`](UnitaryQFT/Product/DigitLinear.lean) samples the degree and labels of a term, then computes three flags for rejection, sign and multiplication by $i$. [`trial_error`](UnitaryQFT/Product/DigitTrial.lean) and [`draw`](UnitaryQFT/Product/TicketDraw.lean) give probability error at most $2^{-29s}$ per term. There are [at most $2^{28s}$ terms](UnitaryQFT/Product/TinyTaylor.lean), so the total error is at most $2^{-s}$.

For a term of degree $k$ with nonzero coefficients, the [remaining acceptance probability](UnitaryQFT/Product/TicketWeight.lean) is $(\pi/4)^k/(k!\,2^e)$, where $e$ accounts for the labels already sampled. We write $1/k!$ as the product of the reciprocals $1/i$ for $1\le i\le k$. Selecting one binary digit of each factor reduces the test to [checking those digits](UnitaryQFT/Product/TicketComparePass.lean) and [one draw with a power-of-two denominator](UnitaryQFT/Product/DigitCoin.lean). [The truncation bound](UnitaryQFT/Product/DigitWeight.lean) controls the omitted digits. [`readAt_linear`](UnitaryQFT/Product/LabelLinear.lean) groups the requested bits into blocks, compacts the referenced blocks twice and reads the resulting smaller table in linear total cost. Queries may repeat and arrive in any order.

These results give the two estimates used by [`assemble`](UnitaryQFT/Product/FixedTrial.lean).

1. For `Masked`, Lean bounds the error after [both correlations](UnitaryQFT/Product/MaskStability.lean) by four times the column error, [implements the correlations](UnitaryQFT/Product/RepresentCorrelation.lean) and [changes the modulus](UnitaryQFT/Product/RepresentMasked.lean). [`Transfer.masked_second`](UnitaryQFT/Product/TransferMasked.lean) carries the two Fourier tails over to the cyclic arrays. [`from_correlation`](UnitaryQFT/Product/MaskRates.lean) accounts for the two support budgets.
2. For `Correction`, the [chunk decomposition](UnitaryQFT/Product/ChunkWiring.lean) leaves a small phase. [`listed_accurate`](UnitaryQFT/Product/RemainderList.lean) approximates it by a list of signed bit products with error at most $2^{-s}$. [`Tiny.of_selection`](UnitaryQFT/Product/TinyCircuit.lean) averages the flags and removes the factor $1/2$ with one amplification step.

Finally, `assemble` combines the two circuits with the cyclic checks. [`linear_trials` and `product_of_local`](UnitaryQFT/Product/FixedUpper.lean) account for the [array dimensions](UnitaryQFT/Product/PaperSizes.lean) for chunks of $\Theta(\log^4 s)$ bits, [arithmetic](UnitaryQFT/Product/FixedCostRate.lean) and [calibration](UnitaryQFT/Product/Calibrate.lean). This gives $\exp(2\pi ixy/2^s)$ on $s$-bit inputs with joint error at most $2^{-s}$ and linear cost at every width. [`circuit_bounds_of_product`](UnitaryQFT/Synthesis/LinearReadout.lean) then gives the QFT and controlled QFT.

### Details of the checks and masks

* **Cyclic checks.** [`Fixed.fixed_rate`](UnitaryQFT/Product/FixedChecks.lean) proves that for all sufficiently large $s$ one can choose an array of $400s\le N<800s$ bits and test pairs of labels of combined weight at most $cN$ for a fixed $c>0$. The two [arithmetic maps](UnitaryQFT/Product/ModularLayers.lean) each cost $O(N)$. This uses the [CSLib Frontier graph theorem](UnitaryQFT/Frontier/), a [decomposition into matchings](UnitaryQFT/Product/BaseDecompose.lean), [converse mixing](UnitaryQFT/Product/Converse.lean) and [the lifted graphs at the required sizes](UnitaryQFT/Product/DyadicLift.lean). The degree is fixed before choosing $s$. The [circuit proof](UnitaryQFT/Product/FixedTrial.lean) uses [finite searches](UnitaryQFT/Classical/GraphPorts.lean) for the graphs and port table. Section 4 below explains the cost bound.
* **First mask.** [`Product.Residual.physical_mask`](UnitaryQFT/Synthesis/PhysicalMask.lean) uses [the voting decoder](UnitaryQFT/Synthesis/SeedVoting.lean) for the same family as the [Fourier tail and uniform error estimates](UnitaryQFT/Product/ResidualFirst.lean). For sufficiently large $k$, translating the mask, reversing the translation, recovering the candidate error bits and [testing whether to accept the transcript](UnitaryQFT/Synthesis/TranscriptCutoff.lean) each take $O(km)$ gates. Here $m$ is the number of bits in each word. The test [counts the candidate errors](UnitaryQFT/Encoding/Population.lean) and compares the count with the cutoff. The theorem gives individual circuit bounds for these operations.
* **Second mask.** [Autocorrelation](UnitaryQFT/Product/Autocorrelation.lean) turns squared Fourier amplitudes into nonnegative coefficients. [`Product.Residual.combine`](UnitaryQFT/Product/ResidualShift.lean) bounds the tail of a bit phase multiplied by two shifted mask factors. [`Product.Residual.second_tails`](UnitaryQFT/Product/ResidualTail.lean) gives the two tails after correlation, assuming the indicated estimates on the input.

### From binary decoding to the QFT

* **Appendix F.** [`Voting.physical_linear`](UnitaryQFT/Synthesis/LinearReadout.lean) gives a systematic code of length at most $4k$ with $O(k)$ gates for both encoding and decoding. The [group construction](UnitaryQFT/Decoder/GridGroups.lean) combines the forward pass with [reconstruction](UnitaryQFT/Decoder/Reassign.lean). Both operate on the retained records. For independent flip probabilities at most $2^{-48}$ the probability of failure for any message is at most $k^{-5}$. The theorem assumes $k\ge 2$ and $\lceil\log_2\lceil\log_2 k\rceil\rceil\ge 20$.
* **Appendix I.** The [encoder and its transpose](UnitaryQFT/Encoding/ReadoutPhysical.lean) cost $O(kq)$ for $k$ labels of $q$ bits each. We [scan](UnitaryQFT/Encoding/ReadoutScan.lean) the $q$ bit positions with one binary decoding call per position, including the cost of updating carries. The [inverse transform layer](UnitaryQFT/Synthesis/InverseLayer.lean) keeps 28 diagonals.
* **Erasure.** We compute the estimates, XOR them into the input and reverse the computation. [The overlap matrix](UnitaryQFT/Synthesis/LabelTest.lean) is diagonal because the Fourier states are orthogonal. For the dyadic parameters $2kq=2^p$ and sufficiently large $p$, [`Readout.linear_physical`](UnitaryQFT/Synthesis/LinearReadout.lean) proves an error of at most $1/12$ on the labeled subspace, including the work registers, using $O(kq)$ gates. This proof has no circuit hypotheses.
* **Assembly.** [The two layers](UnitaryQFT/Synthesis/LabelBounds.lean) give normalized trace overlap at least $9/10$ with the exact transform under the stated phase and erasure bounds. The [direct reduction](UnitaryQFT/Synthesis/FullTwirl.lean) uses two product phases on the full short register to implement the shift average. Choosing the scalar separately for each size does not establish a time bound for generating the circuit.

### Other verified constructions

The proof of [`FiniteWidth.space_upper`](UnitaryQFT/Synthesis/Space.lean) gives both transforms with $O((n+m)b)$ gates and $O(b)$ auxiliary qubits. At error $2^{-n}$, `space_exponential` gives $O(n^2)$ gates and $O(n)$ auxiliary qubits. These results have no circuit hypotheses.

1. In [Space](UnitaryQFT/Synthesis/Space.lean), we reuse a short circuit on overlapping blocks of $O(b)$ qubits. We count the final permutation, the control of each gate and all work qubits. [Reduction](UnitaryQFT/Reduction.lean) bounds the accumulated error and the number of calls.
2. In [FullTransform](UnitaryQFT/Synthesis/FullTransform.lean), we implement a $p$-qubit QFT to joint error $2^{-p}$ with $O(p^2)$ gates and $O(p)$ work qubits. We retain all $p$ diagonals. The only approximation is in preparing and unpreparing a phase-gradient register.
3. In [FullGradient](UnitaryQFT/Synthesis/FullGradient.lean), a single controlled subtraction per stage applies all the phases for that stage. Every stage uses the same gradient register.

A separate construction gives [`FiniteWidth.subquadratic_exponential`](UnitaryQFT/Synthesis/Subquadratic.lean). For both transforms at error $2^{-n}$ it bounds the gates and auxiliary qubits by $C 3^{\lceil\log_2 n\rceil}$. The constant is independent of $n$. This construction uses more auxiliary qubits than the preceding one.

1. [`Arithmetic.product`](UnitaryQFT/Arithmetic/Phase.lean) computes $xy$, applies the phase gradient and uncomputes the product. A single calibration at the end gives joint error at most $2^{-s}$ on $s$-bit inputs.
2. [Karatsuba multiplication](UnitaryQFT/Arithmetic/Karatsuba.lean) uses three products at half the width. [Correlating the gradient](UnitaryQFT/Arithmetic/Correlation.lean) cancels the terms linear in the centered error, and [iteration](UnitaryQFT/Arithmetic/Precision.lean) gives the required precision.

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

This table concerns the alternative construction used to control the classical cost. The proof of the linear gate bound above uses the direct reduction and does not depend on these remaining steps.

| Manuscript | Proved in Lean | Still needed |
| --- | --- | --- |
| Appendices D and J | [Signed cancellation and product-phase error](UnitaryQFT/Phases/Product.lean), [linear-size encoders](UnitaryQFT/Phases/Encoder.lean), [distance and cutoff bounds](UnitaryQFT/Phases/Construction.lean), and [pivot identities](UnitaryQFT/Phases/Pivots.lean) | The [implementation](UnitaryQFT/Synthesis/Finite.lean) still requires the local product phases and a linear cost bound for sampling. [Selector generation](UnitaryQFT/Encoding/SelectorBound.lean) reduces the latter to the cost of processing the requests. |
| Appendices F–I | [Transition law](UnitaryQFT/Subword/Estimate.lean), [recovery given the binary decoder guarantee](UnitaryQFT/Subword/Recovery.lean), and [subword overlap estimates](UnitaryQFT/Subword/Overlap.lean) | Implement both local phases and combine the resulting short product-phase circuits with the subword construction. |
| Appendices E and K–M | [Ideal Taylor correction](UnitaryQFT/Quantum/Ideal.lean), [inverse series](UnitaryQFT/Inverse/Power.lean), [rounding and cutoff bounds](UnitaryQFT/Inverse/Cutoff.lean), and [inverse overlap](UnitaryQFT/Inverse/Normalize.lean) | Implement the coefficient choices, routing, small phases and all three normalization factors at linear total cost. |
| Theorem I.1 | [Gate count, workspace and error bounds](UnitaryQFT/Paper/Linear.lean) using the direct reduction | Verify a generator with the claimed classical bit complexity. The [verified search](UnitaryQFT/Classical/Generate.lean) is too expensive. |

The encoder for Appendix J uses the [shared graph construction](../../adaptive/LinearQFT/Expanders/) in place of the particular construction in Appendix J. Its existence and linear addition counts do not give the running time of a program that lists all the gates.

## 4. Classical preprocessing

The following names are in the `UnitaryQFT.Preprocessing` namespace.

### A program that returns the two circuits

Given $n\ge1$ and $m\ge0$, [`Generate.plain` and `Generate.controlled`](UnitaryQFT/Classical/Generate.lean) return time-ordered lists of Hadamard, $T$ and CNOT gates on numbered wires. They take no circuit or size constant as input. For each successive integer $d$, the search allows $d(n+m)$ gates and $d(m+\lceil\log_2(2n)\rceil)$ work qubits. It stops at the first budget for which both lists pass the test.

1. **Testing a circuit.** Write $J$ for initialization of the work qubits, $W$ for the candidate and $V$ for the target. For $R=WJ-JV$ and $\delta=2^{-m-2}$, the [test](UnitaryQFT/Classical/NormCheck.lean) accepts if $\lVert R\rVert\le\delta$, and acceptance implies $\lVert R\rVert\le2\delta$. The [proof](UnitaryQFT/Classical/NormTest.lean) bounds the norm using entries of repeated squares of $R^\dagger R$. The [gate amplitudes](UnitaryQFT/Classical/ScalarSeed.lean), [Fourier entries](UnitaryQFT/Classical/RadPhase.lean) and [sign comparisons](UnitaryQFT/Classical/Rad.lean) use exact arithmetic.
2. **Termination.** At target error $2^{-m-1}$, the linear gate theorem provides a circuit with joint error at most $\delta$. [`realize_list`](UnitaryQFT/Classical/Physical.lean) places it on numbered wires. Thus a constant budget suffices for all inputs, even though the program starts at zero.
3. **Accuracy.** [`Generate.uniform`](UnitaryQFT/Classical/Uniform.lean) proves that the returned lists obey both resource bounds and have joint error at most $2^{-m-1}$ and diamond error at most $2^{-m}$ [after discarding the work wires](UnitaryQFT/Classical/Discard.lean). [`Generate.arbitrary`](UnitaryQFT/Classical/Uniform.lean) specializes this to $m=\lceil\log_2(1/\varepsilon)\rceil$.
4. **Writing the output.** Each [record](UnitaryQFT/Classical/Binary.lean) contains a two-bit tag and two wire indices. [`Generate.streams`](UnitaryQFT/Classical/Uniform.lean) proves that reading the two streams recovers the original lists. Given the binary addresses, [`Emit.first_halt`](UnitaryQFT/Classical/Emit.lean) counts the steps through the last output bit, including initialization.

**The search is too expensive for Theorem I.1.** At width $s$ and gate budget $s$, [`Search.size_lower`](UnitaryQFT/Classical/SearchSize.lean) gives at least $(2s)^s$ candidates. This even exceeds the $2^{O(s)}$ budget for generating a seed in Appendix G. The lower bound applies only to explicit enumeration.

### Steps toward the paper’s generation time

Let $P=2^p$ be the short transform width and $s_0$ the subword width.

* **Cyclic checks.** [`Graph.seed_search`](UnitaryQFT/Classical/GraphSeed.lean) proves that [the selected graphs](UnitaryQFT/Classical/GraphSearch.lean) and [port table](UnitaryQFT/Classical/GraphPorts.lean) give the screening property at the seed dimensions and linear arithmetic cost. The [count](UnitaryQFT/Classical/GraphCost.lean) of candidates and tests across all levels is $2^{O(s_0)}$. A bound on the bit cost of evaluating them remains to be proved.
* **Seed tables.** [`Seed.selected_word_tables`](UnitaryQFT/Classical/SelectSeed.lean) searches for a list whose diagonal entries meet the required tolerance. It checks just the entries needed for this table. After this search, [simulation](UnitaryQFT/Classical/Seed.lean), [refinement](UnitaryQFT/Classical/DyadicRun.lean) and the [axis corrections](UnitaryQFT/Classical/SeedAxes.lean) cost $O(P)$ under the stated [integer arithmetic charges](UnitaryQFT/Classical/SeedCost.lean). The table has error at most $2^{-16B}$ for $B=2q$ and equals one on both axes.
* **Calibration polynomials.** Given the two seed lists, [`Calibration.table_generation`](UnitaryQFT/Calibration/Joint.lean) computes the polynomials for the mean $\mu$, the amplified Fourier overlap $\gamma$ and its complex conjugate in $O(P)$ bit operations. [The mean](UnitaryQFT/Calibration/Mean.lean) groups the simulated coefficients by the exponent of the root of unity. For the Fourier circuit, [the program](UnitaryQFT/Calibration/Program.lean) approximates the overlap to select three integer thresholds, then computes the resulting polynomial exactly. [The error and coefficient bounds](UnitaryQFT/Calibration/InverseInputs.lean) are the inputs to Appendix M. [`Calibration.joint`](UnitaryQFT/Calibration/Joint.lean) proves that suitable lists exist. The cost starts with those lists in hand.
* **Inverse-power tables.** [`Recenter.from_lists`](UnitaryQFT/Recenter/Generate.lean) computes the digits for all three polynomials in $O(P(1+\log P)^{18})$ bit operations, starting with the two seed lists. [Horner's rule](UnitaryQFT/Recenter/Tabulate.lean) gives each shifted coefficient exactly. The tables share one [rounded argument](UnitaryQFT/Recenter/Long.lean) with $P$ fractional bits per coordinate. For every $m\le P$, the change in each [inverse power](UnitaryQFT/Recenter/Stability.lean) is at most $12m/2^P$. The bound covers the classical input to the coherent inverse circuit. The cost of the circuit that processes those digits is separate.
* **High-precision arithmetic.** [`Fast.arithmetic`](UnitaryQFT/Fast/Complexity.lean) proves quasilinear bit bounds for [recursive integer multiplication](UnitaryQFT/Fast/Multiply.lean) and [integer square roots](UnitaryQFT/Fast/SquareRoot.lean). The transform uses [shifts modulo $2^k+1$](UnitaryQFT/Fast/Residue.lean). [Cancellation](UnitaryQFT/Fast/Orthogonality.lean) works for composite moduli. For the square root, [the residual estimate](UnitaryQFT/Fast/Residual.lean) proves that a single final comparison suffices after the rounded Newton steps.
* **Removing the scale.** For $z=(7/8)(63/64)^3$, [binary long division](UnitaryQFT/Amplifier/Cuts.lean) computes $\lfloor(1+1/(2z))2^{P-1}\rfloor$ with a 22-bit remainder. [The sign circuit](UnitaryQFT/Amplifier/Scale.lean) has amplitude within $2/2^P$ of $1/(2z)$. The [two forward calls and the inverse](UnitaryQFT/Amplifier/Triple.lean) use opposite reflection signs, so the global phase is correct even under control. [`finish_spec`](UnitaryQFT/Amplifier/Finish.lean) proves joint error at most $2^{-k}$ given zero-block error $2^{-(2k+6)}$ or less and $P\ge 2k+6$. [The additional work](UnitaryQFT/Amplifier/Work.lean) is $O(P\log(2P))$ for linear gate and workspace budgets. [`sufficiently_large`](UnitaryQFT/Amplifier/Generate.lean) composes this step with Section V given a program producing the scaled block.
* **Overlapping blocks.** [The scan](UnitaryQFT/Listing/Scan.lean) places each call and its inverse directly on the final wires. It emits the padding, clearing and permutation gates, including the case of a shorter last block. [The control pass](UnitaryQFT/Listing/PlaceControl.lean) expands each gate into at most 75 elementary gates and reuses one scratch qubit. [Both lists](UnitaryQFT/Listing/Guarantee.lean) satisfy the joint and diamond error estimates for the supplied short transform.
* **Combining costs.** [The cost model](UnitaryQFT/Listing/Meter.lean) charges for visits to gate records, operations on their indices and the bit transitions of the serializer. [`Listing.reduce`](UnitaryQFT/Listing/Uniform.lean) gives $O(n\log(2n)+m\log^d(2m))$ if generating the short transform costs $O(P\log^d(2P))$ at width $P$. The only input to this reduction is the short generator with its guarantees. The block schedule and both output lists are computed by the reduction itself. [`Listing.assembled`](UnitaryQFT/Listing/Uniform.lean) verifies the output guarantees using a terminating search for the short list and bounds the cost **after** that search. Meeting the time bound for the short list itself remains open.
