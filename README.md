# Linear-size quantum Fourier transforms

**Antonio Anna Mele, Jens Eisert and Lennart Bittel**

We study how many elementary gates are needed to approximate the quantum Fourier transform on $n$ qubits. The two papers give different constructions.

| Paper | Circuit | Diamond-norm error | Materials |
| --- | --- | --- | --- |
| **arXiv** · [*Approximate quantum Fourier transform with linear gate complexity*](adaptive/) | Adaptive, with measurements and classical feedforward | Inverse polynomial in $n$ | [Lean proofs](adaptive/) · [Compilation theorem on Prove2Me](https://prove2.me/theorems/94621996-4c34-4d52-873a-955d017a8c30) |
| **Hexagon** · [*A linear-size quantum Fourier transform at exponential accuracy*](measurement-free/) | Unitary, without intermediate measurements | $2^{-n}$ | [Paper](measurement-free/paper/measurement-free-qft.pdf) · [LaTeX source](measurement-free/paper/main.tex) · [Lean proofs (partial)](measurement-free/lean/) · [Numerical checks](measurement-free/checks/) |

## Lean verification

**Adaptive QFT.** Lean verifies [Theorem I.1](adaptive/) and [the compilation of the scheduled QFT into a linear number of Clifford+T gates](adaptive/prove2me/).

**Unitary QFT.** At error $2^{-n}$, Lean verifies [circuits for both transforms](measurement-free/lean/UnitaryQFT/Synthesis/Space.lean) using $O(n^2)$ gates and $O(n)$ auxiliary qubits. It also proves a lower bound of $n$ gates. The [linear gate bound](measurement-free/lean/UnitaryQFT/Synthesis/Compressed.lean) still assumes linear-size circuits for the binary decoder and the product phase. The [proof map](measurement-free/lean/ProofMap.md) details these assumptions and the remaining work on classical generation time.

## Reproducing the checks

Clone the full repository. The [unitary proof](measurement-free/lean/#reproducing-the-checks) imports the [adaptive library](adaptive/#verification). With Elan installed, run each check from the repository root. The [compilation project](adaptive/prove2me/#reproduce-the-check) also requires Python 3 and Git.

```sh
(cd adaptive && lake exe cache get && ./scripts/check.sh)
(cd adaptive/prove2me && python3 prepare.py && lake exe cache get && lake build)
(cd measurement-free/lean && lake exe cache get && ./scripts/check.sh)
```

For the numerical checks, run the following from the repository root with Python 3.10 or later and NumPy installed.

```sh
python3 measurement-free/checks/run_all.py
```
