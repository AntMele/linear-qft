# Linear-size quantum Fourier transforms

**Antonio Anna Mele, Jens Eisert and Lennart Bittel**

We study how many elementary gates are needed to approximate the quantum Fourier transform on $n$ qubits. The two papers give different constructions.

| Paper | Circuit | Diamond-norm error | Materials |
| --- | --- | --- | --- |
| **arXiv** · *Approximate quantum Fourier transform with linear gate complexity* | Adaptive, with measurements and classical feedforward | Inverse polynomial in $n$ | [Lean proofs](adaptive/) · [Clifford+T proof (PDF)](adaptive/output/pdf/Adaptive-Clifford-T.pdf) |
| **Hexagon** · *A linear-size quantum Fourier transform at exponential accuracy* | Unitary, without intermediate measurements | $2^{-n}$ | [Paper](measurement-free/paper/measurement-free-qft.pdf) · [LaTeX source](measurement-free/paper/main.tex) · [Numerical checks](measurement-free/checks/) |

Both constructions use $\Theta(n)$ quantum operations at the stated accuracies. The **Lean formalization covers the adaptive arXiv paper only**. The checks for the [measurement-free Hexagon paper](measurement-free/) test specific identities and error estimates on small instances.

## Reproducing the checks

For Lean 4 and Mathlib, follow the [installation instructions](adaptive/) and run

```sh
cd adaptive
./scripts/check.sh
```

For the numerical checks, run the following from the repository root with Python 3.10 or later and NumPy installed.

```sh
python3 measurement-free/checks/run_all.py
```
