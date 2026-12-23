# Optimal Approximate Quantum Fourier Transform · Hexagon v1

> **Current version** · [Hexagon v2](https://hexagonmath.org/2612.05861v2) · [PDF](../hexagon-v2/paper/optimal-qft.pdf) · [Lean proofs](../hexagon-v2/lean/)

**Antonio Anna Mele, Jens Eisert and Lennart Bittel**

This folder preserves the first version of the paper, its numerical checks and the Lean 4 library used by both versions.

[Hexagon 2612.05861v1](https://hexagonmath.org/2612.05861v1) · [PDF](paper/measurement-free-qft.pdf) · [LaTeX source](paper/main.tex) · [Lean proofs](lean/) · [Proof map](lean/ProofMap.md) · [Numerical checks](checks/)

For $n\ge4$ and $0<\varepsilon<1$, the [optimal gate count](lean/UnitaryQFT/Precision/LowerBound.lean#L100) for approximating the $n$-qubit quantum Fourier transform to diamond-norm error at most $\varepsilon$ is **$\Theta(n+\log(1/\varepsilon))$** over Hadamard, $T$ and CNOT gates without measurements. The same bounds hold for the controlled QFT.

[Theorem I.2](lean/UnitaryQFT/TCount/Optimal.lean#L48) shows that the same scaling holds for the expected $T$-count of the QFT, even with adaptive measurements. [Appendix O](lean/UnitaryQFT/TCount/) includes the four-qubit test needed at small sizes.

## Resource bounds in the paper

We count the classical bit operations needed to generate the entire gate list, including the wire indices.

| Diamond norm error | Gates | Auxiliary qubits | Classical bit operations |
| --- | --- | --- | --- |
| $2^{-n}$ | $\Theta(n)$ | $O(n)$ | $\widetilde O(n)$ |
| $n^{-c}$ for fixed $c>0$ | $\Theta(n)$ | $O(\log n)$ | $O(n\log n)$ |
| $0<\varepsilon<1$, $n\ge4$ | $\Theta(n+\log(1/\varepsilon))$ | $O(\log(2n/\varepsilon))$ | $\widetilde O(n+\log(1/\varepsilon))$ |

Here $\widetilde O$ suppresses polylogarithmic factors. A CNOT may act on any pair of qubits. The error bound holds even when the input is entangled with a reference.

Appendix N proves the lower bound even with arbitrarily many zero-initialized auxiliary qubits that may be discarded. For $n\le3$, both transforms can be implemented exactly.

## How the construction works

We reduce the QFT to shorter transforms on overlapping pairs of blocks. Within each short transform, we arrange the couplings in two layers and implement the phases in each layer together. Averaging coherently over shifts of the input and output reduces the effect of reordering the couplings to a single scalar that we can correct.

Section I.A gives an overview of the proof, and Section I.B compares the two constructions. Section III reduces the QFT to shorter transforms, Section IV implements them and Section V derives the error and resource bounds. The constants in the unitary construction are very large. At inverse-polynomial error, we expect the earlier adaptive circuit to be more practical.

## Lean verification

Lean proves the [gate, workspace and error bounds](lean/UnitaryQFT/Paper/Linear.lean) for the QFT and controlled QFT without additional hypotheses. At diamond error $2^{-n}$ each transform needs at least $n$ gates over the stated alphabet, and $O(n)$ gates and auxiliary qubits suffice.

For arbitrary $0<\varepsilon<1$, the same result gives $O(n+\log(1/\varepsilon))$ gates and $O(\log(2n/\varepsilon))$ auxiliary qubits. For $n\ge4$, [Appendix N](lean/UnitaryQFT/Precision/LowerBound.lean#L100) gives a matching lower bound.

**Expected $T$-count.** [Theorem I.2](lean/UnitaryQFT/TCount/Optimal.lean#L48) proves that $\Theta(n+\log(1/\varepsilon))$ $T$ gates are necessary in expectation and sufficient on every run. The [lower bound](lean/UnitaryQFT/TCount/) allows free Clifford gates, auxiliary qubits in stabilizer states, Pauli measurements and classical feedforward. It holds even for a uniformly random basis input.

**Classical preprocessing.** [The circuit generator](lean/UnitaryQFT/Sandwich/Algorithm.lean) produces both gate lists using the short transform of Lemma III.2. The quasilinear classical running time in Theorem I.1 remains unverified in Lean. See the [proof map](lean/ProofMap.md) and [build instructions](lean/#reproducing-the-checks).

## Reproducing the paper and checks

The [source](paper/main.tex) includes the figures and bibliography. With a full TeX Live installation, run the following from this directory to generate `paper/build/main.pdf`.

```sh
cd paper
latexmk -pdf -outdir=build main.tex
```

The [nine small-instance checks](checks/README.md) test individual identities and error estimates, including the [four-qubit test](checks/check_tcount.py). Run them from this directory with Python 3.10 or later and NumPy.

```sh
python3 checks/run_all.py
```
