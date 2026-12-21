# Linear-size quantum Fourier transforms

**Antonio Anna Mele, Jens Eisert and Lennart Bittel**

We study how many elementary gates are needed to approximate the quantum Fourier transform on $n$ qubits. The two papers give different constructions.

| Paper | Circuit | Diamond-norm error | Materials |
| --- | --- | --- | --- |
| **arXiv** · *Approximate quantum Fourier transform with linear gate complexity* | Adaptive, with measurements and classical feedforward | Inverse polynomial in $n$ | [Lean proofs](adaptive/) · [Clifford+T proof (PDF)](adaptive/output/pdf/Adaptive-Clifford-T.pdf) |
| **Hexagon** · *A linear-size quantum Fourier transform at exponential accuracy* | Unitary, without intermediate measurements | $2^{-n}$ | [Paper](measurement-free/paper/measurement-free-qft.pdf) · [LaTeX source](measurement-free/paper/main.tex) · [Lean proofs (partial)](measurement-free/lean/) · [Numerical checks](measurement-free/checks/) |

Both papers give linear gate counts at the stated accuracies. The [adaptive formalization](adaptive/) covers the main theorem of the arXiv paper. For the [unitary paper](measurement-free/), Lean verifies the ideal construction and the lower bounds. The finite-gate upper bounds remain conditional and the classical generation time is open in Lean. See the [proof map](measurement-free/lean/ProofMap.md) for the precise scope.

## Reproducing the checks

For Lean 4 and Mathlib, follow the [installation instructions](adaptive/). Run either check from the repository root.

```sh
(cd adaptive && ./scripts/check.sh)
(cd measurement-free/lean && ./scripts/check.sh)
```

For the numerical checks, run the following from the repository root with Python 3.10 or later and NumPy installed.

```sh
python3 measurement-free/checks/run_all.py
```
