# Adaptive QFT · Lean formalization

A Lean 4 and Mathlib formalization of *Approximate quantum Fourier transform with linear gate complexity* by Antonio A. Mele, Jens Eisert and Lennart Bittel.

This folder contains the Lean proofs for the **adaptive arXiv paper**. The [Hexagon paper](../measurement-free/) concerns a different circuit that attains exponential accuracy without measurements.

## Main result

[Theorem I.1 in Lean](LinearQFT/Paper/Main.lean) is named `LinearQFT.optimal_approximate_qft`. It combines the three resource bounds below for **one circuit with one classical controller**. The [quantum bounds and modular recovery](LinearQFT/Paper/Quantum.lean) and the [lower bound](LinearQFT/Bounds/Physical.lean) are unconditional. For the classical running time, the current proof takes two [graph algorithms](LinearQFT/External/Expanders.lean) with their cost bounds as inputs. The adaptive Clifford+T compilation is a separate claim after Theorem I.1.

## Statement

For every fixed inverse-polynomial accuracy, and all sufficiently large input widths `n`, the target channel is the positive-sign Fourier transform modulo `2^n`. The paper bounds the **unhalved** diamond norm, including inputs entangled with an arbitrary reference. The resource bounds are worst-case over outcomes, without postselection.

| Resource | Bound in Theorem I.1 |
| --- | --- |
| Elementary quantum operations | Θ(n) |
| Classical bit operations, including instructions and feedforward | O(n log n) |
| Auxiliary qubits | O(log² n) |

Each exact one-qubit gate, single-qubit measurement, reset or CNOT counts as one operation. Output must return to the input wires. The proof also bounds the controller’s working memory by O(log² n) bits, as stated in Section V. The separate adaptive Clifford+T compilation claim concerns gate count only.

## Verification

See the [proof map](docs/ProofMap.md) for the exact statements, proofs and hypotheses. An explicit premise is still a premise even when the dependency audit succeeds.

The project pins Lean and Mathlib to v4.24.0. With Elan installed, run the following in this directory.

```sh
lake exe cache get
./scripts/check.sh
```

The LaTeX manuscript, credentials, proof caches and generated binaries are excluded from the repository.

### How to check this without knowing Lean

Open [the proof map](docs/ProofMap.md) and follow a link to a named theorem.
The part of the declaration before `:= by` is the statement. Parameters in
parentheses such as `(err : ...)` are premises. Everything following
`:= by` is the proof. To check the files locally after getting the Mathlib
cache, run `./scripts/check.sh`. It builds the project and checks the axioms
used by the project declarations. Only Lean's standard `propext`,
`Quot.sound` and `Classical.choice` are allowed. The audit rejects incomplete
proofs. Explicit hypotheses are visible in the theorem statements, so the
proof map is essential for interpreting the audit.
