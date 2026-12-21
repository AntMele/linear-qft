# Proof map

[Verification status](README.md) · [Manuscript](../paper/measurement-free-qft.pdf) · [Audit](scripts/Audit.lean)

All names below are in the `UnitaryQFT` namespace. The files follow the mathematical construction. Start with the statements in [Paper/Accuracy.lean](UnitaryQFT/Paper/Accuracy.lean).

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

The ideal circuit uses the exact value of the overlap for its calibration. The finite-gate argument below instead targets a fixed overlap $(63/64)^3$.

## 2. Finite-gate resource bounds

[`Implements`](UnitaryQFT/Paper/Statement.lean) requires one measurement-free circuit with both error bounds. It counts persistent work registers and the maximum temporary workspace together. [`Alphabet`](UnitaryQFT/Circuit/Alphabet.lean) records both costs for the exact Hadamard, $T$, CNOT alphabet. The proof expands each permitted eighth-turn rotation or bit flip into at most nine gates without additional workspace.

The **unconditional** results [`gate_lower`](UnitaryQFT/Bounds/Lower.lean) and [`controlled_gate_lower`](UnitaryQFT/Bounds/ControlledLower.lean) test the all-zero data input. For the controlled transform the control starts in one.

For the **conditional** results `Dyadic.finite_upper` and `Dyadic.finite_exponential`, one can read the proof from the final circuit back to the remaining hypothesis.

| Step | What is checked | Proof |
| --- | --- | --- |
| Both transforms | Explicit costs and accuracy, including one extra scratch qubit for controlling gates | [Statement](UnitaryQFT/Paper/Statement.lean) · [Controlled](UnitaryQFT/Circuit/Controlled.lean) |
| Arbitrary input size | Number and width of overlapping calls, truncation, reuse of workspace, and output permutation | [Reduction](UnitaryQFT/Reduction.lean) · [Overlap](UnitaryQFT/Circuit/Overlap.lean) · [Routing](UnitaryQFT/Circuit/Routing.lean) |
| Short transform | Gate count for rescaling and amplification using two forward calls and one inverse | [Main](UnitaryQFT/Main.lean) · [Amplify](UnitaryQFT/Circuit/Amplify.lean) |
| Required overlap | The truncated inverse series normalizes the comparison loss. A bound on the error of the implemented block implies the required trace estimate | [Normalize](UnitaryQFT/Inverse/Normalize.lean) · [Construction](UnitaryQFT/Paper/Construction.lean) |

The open premise is [`Dyadic.FiniteImplementation K G`](UnitaryQFT/Paper/Accuracy.lean). For the prescribed parameters and $K(\ell+1)\le P$, [`Realization`](UnitaryQFT/Paper/Construction.lean) requires a unitary $U$ whose zero block approximates the normalized comparison block, and a circuit $S$ whose zero block approximates the corrected average built from $U$. Both errors must be at most $2^{-\ell}$. The circuit $S$ must use at most $GP$ gates in the intermediate alphabet, $GP$ persistent work bits and $GP$ scratch bits. The zero block is the matrix obtained by initializing and projecting the work registers onto zero.

## 3. Ingredients for the open premise

| Manuscript | Proved in Lean | Still needed |
| --- | --- | --- |
| Appendices D and J | [Signed cancellation and product-phase error](UnitaryQFT/Phases/Product.lean), [linear-size encoders](UnitaryQFT/Phases/Encoder.lean), [distance and cutoff bounds](UnitaryQFT/Phases/Construction.lean), and [pivot identities](UnitaryQFT/Phases/Pivots.lean) | Connect the random skew matrix to the pivot construction and realize the signed sum as a finite circuit with the stated costs. The local residual bounds are hypotheses. |
| Appendices F–I | [Transition law](UnitaryQFT/Subword/Estimate.lean), [recovery given the binary decoder guarantee](UnitaryQFT/Subword/Recovery.lean), and [subword overlap estimates](UnitaryQFT/Subword/Overlap.lean) | Prove the required decoder guarantee and assemble the cyclic checks and short product-phase circuits with the stated gate and workspace bounds. |
| Appendices E and K–M | [Ideal Taylor correction](UnitaryQFT/Quantum/Ideal.lean), [inverse series](UnitaryQFT/Inverse/Power.lean), [rounding and cutoff bounds](UnitaryQFT/Inverse/Cutoff.lean), and [inverse overlap](UnitaryQFT/Inverse/Normalize.lean) | Implement the coefficient choices, routing, small phases and all three normalization factors at linear total cost. |
| Theorem I.1 | Quantum bounds conditional on the finite implementation | Construct a deterministic generator for the full gate list and verify the claimed classical bit complexity. |

The encoder uses the [shared graph construction](../../adaptive/LinearQFT/Expanders/) in place of the particular construction in Appendix J. Its existence and linear addition counts do not give the running time of a program that lists all the gates.
