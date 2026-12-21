# Linear-size quantum Fourier transforms

**Antonio Anna Mele, Jens Eisert and Lennart Bittel**

We study how many elementary gates are needed to approximate the quantum Fourier transform on $n$ qubits. The two papers give different constructions.

| Paper | Circuit | Diamond-norm error | Materials |
| --- | --- | --- | --- |
| **arXiv** · *Approximate quantum Fourier transform with linear gate complexity* | Adaptive, with measurements and classical feedforward | Inverse polynomial in $n$ | [Lean proofs](adaptive/) · [Compilation theorem on Prove2Me](https://prove2.me/theorems/94621996-4c34-4d52-873a-955d017a8c30) |
| **Hexagon** · *A linear-size quantum Fourier transform at exponential accuracy* | Unitary, without intermediate measurements | $2^{-n}$ | [Paper](measurement-free/paper/measurement-free-qft.pdf) · [LaTeX source](measurement-free/paper/main.tex) · [Lean proofs (partial)](measurement-free/lean/) · [Numerical checks](measurement-free/checks/) |

Both papers give linear gate counts at the stated accuracies. For the adaptive paper, Lean verifies [Theorem I.1](adaptive/) and [the compilation of the scheduled QFT into a linear number of Clifford+T gates](adaptive/prove2me/). For the [unitary paper](measurement-free/), Lean verifies the gate lower bounds and the error and workspace bounds with a larger gate count. The linear upper bound still depends on the binary decoder and product-phase circuits. The classical generation time has not been formalized. See the [proof map](measurement-free/lean/ProofMap.md) for the precise scope.

## Reproducing the checks

For Lean 4 and Mathlib, follow the [installation instructions](adaptive/). Run the following checks from the repository root. The second check uses Python 3 and the Lean version pinned by the [compilation project](adaptive/prove2me/).

```sh
(cd adaptive && ./scripts/check.sh)
(cd adaptive/prove2me && python3 prepare.py && lake exe cache get && lake build)
(cd measurement-free/lean && ./scripts/check.sh)
```

For the numerical checks, run the following from the repository root with Python 3.10 or later and NumPy installed.

```sh
python3 measurement-free/checks/run_all.py
```
