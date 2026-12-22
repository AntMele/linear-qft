# Linear-size quantum Fourier transforms

**Antonio Anna Mele, Jens Eisert and Lennart Bittel**

> **Optimal Approximate Quantum Fourier Transform** · [Hexagon 2612.05861](https://hexagonmath.org/2612.05861) · [PDF](https://github.com/AntMele/linear-qft/blob/main/measurement-free/paper/measurement-free-qft.pdf)
>
> This is the revised version of *A linear-size quantum Fourier transform at exponential accuracy*, cited as Ref. [48] in the adaptive paper.
>
> The companion paper now includes the [**matching lower bound**](measurement-free/lean/UnitaryQFT/Precision/LowerBound.lean#L100) (Appendix N). For $n\ge4$ and $0<\varepsilon<1$, the optimal gate count for approximating the $n$-qubit QFT to diamond-norm error $\varepsilon$ with a unitary circuit over $\lbrace H,T,\mathrm{CNOT}\rbrace$ is $\Theta(n+\log(1/\varepsilon))$. [Theorem I.2](measurement-free/lean/UnitaryQFT/TCount/Optimal.lean#L48) gives the same scaling for the expected $T$-count even with adaptive measurements (Appendix O).

We study how many elementary gates are needed to approximate the quantum Fourier transform on $n$ qubits. The two papers give different constructions.

| Paper | Circuit | Diamond-norm error | Materials |
| --- | --- | --- | --- |
| **[arXiv 2612.35432](https://arxiv.org/abs/2612.35432)** · [*Approximate quantum Fourier transform with linear gate complexity*](adaptive/) | Adaptive, with measurements and classical feedforward | Inverse polynomial in $n$ | [Lean proofs](adaptive/) · [Compilation theorem on Prove2Me](https://prove2.me/theorems/94621996-4c34-4d52-873a-955d017a8c30) |
| **[Hexagon](https://hexagonmath.org/2612.05861)** · [*Optimal Approximate Quantum Fourier Transform* (PDF)](https://github.com/AntMele/linear-qft/blob/main/measurement-free/paper/measurement-free-qft.pdf) | Unitary, without intermediate measurements | $0<\varepsilon<1$ | [Overview](measurement-free/) · [LaTeX source](measurement-free/paper/main.tex) · [Lean circuit proofs](measurement-free/lean/) · [Numerical checks](measurement-free/checks/) |

## Lean verification

**Adaptive QFT.** Lean verifies [Theorem I.1](adaptive/) and [the compilation of the scheduled QFT into a linear number of Clifford+T gates](adaptive/prove2me/). [Check both proofs with one command](#adaptive-qft).

**Unitary QFT.** Lean proves the [gate, workspace and error bounds](measurement-free/lean/UnitaryQFT/Paper/Linear.lean) for the QFT and controlled QFT without additional hypotheses. At diamond error $2^{-n}$ each transform needs at least $n$ gates over Hadamard, $T$ and CNOT, and $O(n)$ gates and auxiliary qubits suffice.

For arbitrary $0<\varepsilon<1$, the same result gives $O(n+\log(1/\varepsilon))$ gates and $O(\log(2n/\varepsilon))$ auxiliary qubits. For $n\ge4$, [Appendix N](measurement-free/lean/UnitaryQFT/Precision/LowerBound.lean#L100) gives a matching lower bound.

**Expected $T$-count.** [Theorem I.2](measurement-free/lean/UnitaryQFT/TCount/Optimal.lean#L48) proves that $\Theta(n+\log(1/\varepsilon))$ $T$ gates are necessary in expectation and sufficient on every run. The [lower bound](measurement-free/lean/UnitaryQFT/TCount/) allows free Clifford gates, auxiliary qubits in stabilizer states, Pauli measurements and classical feedforward. It holds even for a uniformly random basis input.

**Classical preprocessing.** [The circuit generator](measurement-free/lean/UnitaryQFT/Sandwich/Algorithm.lean) produces both gate lists using the short transform of Lemma III.2. The quasilinear classical running time in Theorem I.1 remains unverified in Lean. See the [proof map](measurement-free/lean/ProofMap.md) and [build instructions](measurement-free/lean/#reproducing-the-checks).

## Reproducing the checks

### Adaptive QFT

From the root of a full clone, run

```sh
./check-adaptive.sh
```

You need [Elan](https://github.com/leanprover/elan#installation), Bash, Git, Python 3, curl and tar. On Windows, use WSL. The first run needs internet access to install the pinned Lean versions and fetch the dependencies.

The [script](check-adaptive.sh) runs two checks in order.

1. **Theorem I.1** · Lean 4.24.0 builds the [adaptive proof](adaptive/#verification), audits the axioms of every project declaration and replays the proofs in the kernel.
2. **Section V** · Lean 4.33.1 checks the [Clifford+T compilation proof](adaptive/prove2me/#reproduce-the-check), including the gate count, diamond-norm error and axiom dependencies.

The script stops at the first failure. A successful run ends with `All adaptive QFT checks passed.` You can run the same command again to reuse the local caches.

### Unitary QFT

The [unitary proof](measurement-free/lean/#reproducing-the-checks) imports the [adaptive library](adaptive/#verification). From the repository root, run the following command to check both bounds in [`optimal_precision`](measurement-free/lean/UnitaryQFT/Precision/LowerBound.lean#L100) and the [adaptive $T$-count in Theorem I.2](measurement-free/lean/UnitaryQFT/TCount/Optimal.lean#L48).

```sh
(cd measurement-free/lean && lake exe cache get && ./scripts/check.sh)
```

For the numerical checks, run the following from the repository root with Python 3.10 or later and NumPy installed.

```sh
python3 measurement-free/checks/run_all.py
```
