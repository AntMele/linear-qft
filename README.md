# Linear-size approximate quantum Fourier transform

A Lean 4 formalization in progress of *Approximate quantum Fourier transform with linear gate complexity* by Antonio A. Mele, Jens Eisert and Lennart Bittel.

The target is the **adaptive** construction with inverse-polynomial error. The separate measurement-free construction at exponential accuracy is a different manuscript.

## Target

For every fixed inverse-polynomial accuracy, and all sufficiently large input widths `n`, the target channel is the positive-sign Fourier transform modulo `2^n`. The paper bounds the **unhalved** diamond norm, including inputs entangled with an arbitrary reference. The resource bounds are worst-case over outcomes, without postselection.

| Resource | Bound in Theorem I.1 |
| --- | --- |
| Elementary quantum operations | Θ(n) |
| Classical bit operations, including instructions and feedforward | O(n log n) |
| Auxiliary qubits | O(log² n) |

Each exact one-qubit gate, single-qubit measurement, reset or CNOT counts as one operation. Output must return to the input wires. The separate adaptive Clifford+T compilation claim concerns gate count only.

## Verification

This repository is under construction. Do not cite the complete theorem as verified on the basis of a successful build. See the [proof map](docs/ProofMap.md) for the exact statements and dependencies.

The project pins Lean and Mathlib to v4.24.0. With Elan installed, run the following in this directory.

```sh
lake exe cache get
lake build
```

The LaTeX manuscript, credentials, proof caches and generated binaries are excluded from the repository.
