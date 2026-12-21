# Adaptive QFT · Lean formalization

A Lean 4 and Mathlib formalization of *Approximate quantum Fourier transform with linear gate complexity* by Antonio A. Mele, Jens Eisert and Lennart Bittel.

This folder contains the Lean proofs for the **adaptive arXiv paper**. The [Hexagon paper](../measurement-free/) concerns a different circuit that attains exponential accuracy without measurements.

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

The [proof map](docs/ProofMap.md) lists the Lean results for Theorem I.1 and all seven lemmas. To check the adaptive QFT proof with Lean and Mathlib v4.24.0, run the following in this directory with Elan installed.

```sh
lake exe cache get
./scripts/check.sh
```

The [Clifford+T proof](prove2me/) checks the translation, compiler and final error together in Lean v4.33.1. The adaptive manuscript is maintained separately.

### How to check this without knowing Lean

Open [the proof map](docs/ProofMap.md) and follow a link to a named theorem.
The part of the declaration before `:= by` is the statement. The parameters before
the conclusion list the inputs and the conditions they must satisfy. Everything following
`:= by` is the proof. To check the files locally after getting the Mathlib
cache, run `./scripts/check.sh`. It builds the project and checks the axioms
used by the project declarations. Only Lean's standard `propext`,
`Quot.sound` and `Classical.choice` are allowed. The audit checks every source module and rejects incomplete proofs.
It also tests the types of the main result and the compilation budget, so adding a new hypothesis to either statement fails the check.

Finally, [the replay script](scripts/Replay.lean) asks Lean's kernel to check the compiled declarations again, starting with just the external imports. Its count is smaller than the audit's because the same equation lemma can occur in several modules and the compiler generates extra executable code for recursive definitions. The script checks that repeated proofs are identical. It rechecks the logical definitions and all proofs.
