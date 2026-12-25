# Adaptive QFT · Lean formalization

[**Approximate quantum Fourier transform with linear gate complexity**](https://arxiv.org/abs/2612.35432) · [PDF](https://arxiv.org/pdf/2612.35432)

This folder contains the Lean 4 proofs for the adaptive QFT by Antonio Anna Mele, Jens Eisert and Lennart Bittel.

[**Manuscripts**](../arXiv/) · [V1](../arXiv/V1/) · [V2](../arXiv/V2/) · [V3 experimental](../arXiv/V3_experimental/) · [V4 experimental](../arXiv/V4_experimental/)

These proofs cover Theorem I.1 and Section V. The additional depth results in [V3, Appendix E](../arXiv/V3_experimental/paper/v3_QFT_A.pdf#page=22) and [V4, Appendix F](../arXiv/V4_experimental/paper/v4_QFT_A.pdf#page=28) have written proofs and [finite checks](../arXiv/V4_experimental/checks/). Their Lean verification remains open.

**Unitary companion.** In [Optimal Approximate Quantum Fourier Transform](https://hexagonmath.org/2612.05861v2), a unitary circuit achieves linear size and logarithmic depth at diamond-norm error $2^{-n}$. See the [Hexagon v2 paper](../hexagon-v2/paper/optimal-qft.pdf) and its [Lean proofs](../hexagon-v2/lean/).

**[Check the entire adaptive proof](#verification)** · [Proof map](docs/ProofMap.md) · [Clifford+T compilation](prove2me/)

## Main result

[Theorem I.1 in Lean](LinearQFT/Paper/Main.lean) is named `LinearQFT.optimal_approximate_qft`. It combines the three resource bounds below for **one circuit with one classical controller**. The statement takes only the accuracy polynomial and the conditions on its degree and leading coefficient. The proof includes the [lower bound](LinearQFT/Bounds/Physical.lean), the [decoder and resource preparation](LinearQFT/Paper/Factory.lean) and the [two programs that compute the graph](LinearQFT/BitCode/Explicit.lean).

## Statement

[Read the full statement in Lean](LinearQFT/Paper/Statement.lean). The theorem `paper_statement` writes out the bounds together, including the gate count on each measurement history. It measures the error using the supremum over all finite reference systems, with $\|X\|_1=\operatorname{tr}\sqrt{X^\dagger X}$. The circuit uses at most half the error budget, leaving the other half for compilation.

For every fixed inverse-polynomial accuracy, and all sufficiently large input widths `n`, the target channel is the positive-sign Fourier transform modulo `2^n`. The diamond norm is **unhalved**. The resource bounds are worst-case over outcomes, without postselection.

| Resource | Bound in Theorem I.1 |
| --- | --- |
| Elementary quantum operations | Θ(n) |
| Classical bit operations, including instructions and feedforward | O(n log n) |
| Auxiliary qubits | O(log² n) |

Each exact one-qubit gate, single-qubit measurement, reset or CNOT counts as one operation. Output must return to the input wires. The proof also bounds the controller’s working memory by O(log² n) bits, as stated in Section V.

### The graph used for decoding

Appendix C calls for a family of sparse graphs whose neighbors can be computed efficiently. We prove that such a family exists using a different construction from the one cited in the paper. We choose a single finite table by a counting argument, then prove that two fixed bit programs using that table return the correct dimensions and sorted neighbors within the required time. The proof gives an asymptotic existence result. We do not enumerate the table or supply a practical decoder implementation.

## Compilation in Section V

[Theorem `clifford_t_qft`](prove2me/Bridge/Main.lean) proves that, for any fixed inverse-polynomial accuracy $\varepsilon$, the adaptive QFT can be implemented with $O(n)$ gates from $\{H,T,\mathrm{CNOT}\}$ and diamond-norm error at most $\varepsilon$.

We [translate the scheduled circuit](prove2me/Bridge/Physical.lean) into the model of [Zhang et al., Theorem 1 and Remark 5](https://prove2.me/theorems/94621996-4c34-4d52-873a-955d017a8c30) and apply their [compilation theorem](prove2me/Specialization.lean). The original circuit and the compilation each contribute at most $\varepsilon/2$ to the error. The gate bound holds for every sequence of measurement outcomes. It counts unitary gates and gives no bound on the compiled circuit's workspace or classical runtime.

## Verification

To check **Theorem I.1, all seven lemmas and the Section V Clifford+T proof**, run the following from the **repository root**. See the [prerequisites](../README.md#adaptive-qft).

```sh
./check-adaptive.sh
```

The [script](../check-adaptive.sh) selects Lean 4.24.0 for the main proof and Lean 4.33.1 for the [Clifford+T proof](prove2me/). It prints `All adaptive QFT checks passed.` only after both checks succeed.

To check just the main proof, run `lake exe cache get && ./scripts/check.sh` inside `adaptive/`. The [proof map](docs/ProofMap.md) links each result to its Lean statement. The [adaptive archive](../arXiv/) contains the manuscripts for all three versions.

### How to check this without knowing Lean

Open [the proof map](docs/ProofMap.md) and follow a link to a named theorem.
The part of the declaration before `:= by` is the statement. The parameters before
the conclusion list the inputs and the conditions they must satisfy. Everything following
`:= by` is the proof. The [main check](scripts/check.sh) builds the project and checks the axioms
used by the project declarations. Only Lean's standard `propext`,
`Quot.sound` and `Classical.choice` are allowed. The audit checks every source module and rejects incomplete proofs.
It also tests the types of the main result and the compilation budget. The
[last test](scripts/Audit.lean#L75-L99) checks that `paper_statement` supplies all
the bounds at once, with one controller chosen before the input width.

To compare the formal statement with Theorem I.1, read the
[QFT matrix](LinearQFT/Fourier/QFT.lean#L30-L39), the
[diamond norm](LinearQFT/Quantum/Diamond.lean#L12-L16), the
[operation count](LinearQFT/Bounds/Touches.lean#L13-L23) and the
[controller cost](LinearQFT/Control/Controller.lean#L13-L28).
Lean checks the theorem under these definitions. Deciding whether the
definitions capture the model in the paper still requires reading them.

Finally, [the replay script](scripts/Replay.lean) asks Lean's kernel to check the compiled declarations again, starting with just the external imports. Its count is smaller than the audit's because the same equation lemma can occur in several modules and the compiler generates extra executable code for recursive definitions. The script checks that repeated proofs are identical. It rechecks the logical definitions and all proofs.
