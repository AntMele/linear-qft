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

We apply [Zhang et al., Theorem 1 and Remark 5](https://prove2.me/theorems/94621996-4c34-4d52-873a-955d017a8c30) to the adaptive circuit. The theorem allows the choice of each gate to depend on earlier measurement outcomes.

* [`compilation_budget`](LinearQFT/Paper/Compilation.lean) gives a linear gate budget $G=gn$ and a fixed exponent $d>0$ such that $1/(2G^d)\leq\varepsilon/2$. It also proves that an implementation within this distance of our circuit has error at most $\varepsilon$ on every input state, including inputs entangled with a reference.
* [`compile_linear`](prove2me/Specialization.lean) applies the [Prove2Me proof](prove2me/) with these parameters. It gives an adaptive Clifford+T circuit with $O(n)$ gates and the required compilation error.

The projects use different Lean versions and circuit models. We explain the [translation between them](docs/ProofMap.md#adaptive-compilation) in the proof map. This translation is the part of the compilation argument that remains outside Lean. Theorem I.1 is independent of it.

## Verification

The [proof map](docs/ProofMap.md) lists the Lean results for Theorem I.1 and all seven lemmas. To check the adaptive QFT proof with Lean and Mathlib v4.24.0, run the following in this directory with Elan installed.

```sh
lake exe cache get
./scripts/check.sh
```

The [Prove2Me check](prove2me/) runs separately with Lean v4.33.1. The adaptive manuscript is maintained separately.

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
