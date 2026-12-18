# Adaptive QFT · Lean formalization

A Lean 4 and Mathlib formalization of *Approximate quantum Fourier transform with linear gate complexity* by Antonio A. Mele, Jens Eisert and Lennart Bittel.

This folder contains the Lean proofs for the **adaptive arXiv paper**. The [Hexagon paper](../measurement-free/) concerns a different circuit that attains exponential accuracy without measurements.

## Main result

[Theorem I.1 in Lean](LinearQFT/Paper/Main.lean) is named `LinearQFT.optimal_approximate_qft`. It combines the three resource bounds below for **one circuit with one classical controller**. The statement takes only the accuracy polynomial and the conditions on its degree and leading coefficient. The proof includes the [lower bound](LinearQFT/Bounds/Physical.lean), the [decoder and resource preparation](LinearQFT/Paper/Factory.lean) and the [two programs that compute the graph](LinearQFT/BitCode/Explicit.lean).

## Statement

[Read the full statement in Lean](LinearQFT/Paper/Statement.lean). The theorem `paper_statement` writes out the bounds together, including the gate count on each measurement history. It measures the error using the supremum over all finite reference systems, with $\|X\|_1=\operatorname{tr}\sqrt{X^\dagger X}$. The adaptive circuit uses at most half the error budget. Compiling that same circuit to Clifford+T adds at most the other half.

For every fixed inverse-polynomial accuracy, and all sufficiently large input widths `n`, the target channel is the positive-sign Fourier transform modulo `2^n`. The diamond norm is **unhalved**. The resource bounds are worst-case over outcomes, without postselection.

| Resource | Bound in Theorem I.1 |
| --- | --- |
| Elementary quantum operations | Θ(n) |
| Classical bit operations, including instructions and feedforward | O(n log n) |
| Auxiliary qubits | O(log² n) |

Each exact one-qubit gate, single-qubit measurement, reset or CNOT counts as one operation. Output must return to the input wires. The proof also bounds the controller’s working memory by O(log² n) bits, as stated in Section V.

### The graph used for decoding

Appendix C calls for a family of sparse graphs whose neighbors can be computed efficiently. We prove that such a family exists using a different construction from the one cited in the paper. We choose a single finite table by a counting argument, then prove that two fixed bit programs using that table return the correct dimensions and sorted neighbors within the required time. The proof gives an asymptotic existence result. We do not enumerate the table or supply a practical decoder implementation.

## Adaptive Clifford+T compilation

[Read the five-page proof](output/pdf/Adaptive-Clifford-T.pdf) · [Source and build instructions](docs/clifford-t/)

[Theorem `clifford_t_qft`](LinearQFT/Paper/CliffordT.lean) proves the separate claim immediately after Theorem I.1. We compile the same adaptive circuit to H, T and CNOT, with measurements and resets. The total cost is linear on every branch, including the preparation of all phase states and the branch where the circuit exhausts its budget. The diamond-norm bound includes all branches.

The [physical version](LinearQFT/Paper/Hardware.lean) also checks the address of every gate. It allows only H, T, CNOT, reset and computational readout. It generates every random bit with these operations and returns the output to the original wires. This extra check uses O(n) auxiliary qubits. The O(log² n) space and O(n log n) classical time in Theorem I.1 apply to the original adaptive circuit.

## Verification

The [proof map](docs/ProofMap.md) connects each statement to the relevant section of the paper. The entry points for Theorem I.1, the decoder, resource preparation and the Clifford+T claim require no unproved graph, quantum or compilation lemma.

The [entry points for all six lemmas](docs/ProofMap.md#proof-map) follow the numbering in the manuscript. The project pins Lean and Mathlib to v4.24.0. With Elan installed, run the following in this directory.

```sh
lake exe cache get
./scripts/check.sh
```

The adaptive manuscript is maintained separately. Only the source and build instructions are needed to check the Lean proofs.

### How to check this without knowing Lean

Open [the proof map](docs/ProofMap.md) and follow a link to a named theorem.
The part of the declaration before `:= by` is the statement. The parameters before
the conclusion list the inputs and the conditions they must satisfy. Everything following
`:= by` is the proof. To check the files locally after getting the Mathlib
cache, run `./scripts/check.sh`. It builds the project and checks the axioms
used by the project declarations. Only Lean's standard `propext`,
`Quot.sound` and `Classical.choice` are allowed. The audit checks every source module and rejects incomplete proofs.
It also tests the types of the main result and the addressed Clifford+T
result, so adding a new hypothesis to either statement fails the check.

Finally, [the replay script](scripts/Replay.lean) asks Lean's kernel to check the compiled declarations again, starting with just the external imports. Its count is smaller than the audit's because the same equation lemma can occur in several modules and the compiler generates extra executable code for recursive definitions. The script checks that repeated proofs are identical. It rechecks the logical definitions and all proofs.
