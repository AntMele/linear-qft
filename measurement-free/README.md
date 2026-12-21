# A linear-size quantum Fourier transform at exponential accuracy

**Antonio Anna Mele, Jens Eisert and Lennart Bittel**

This folder contains the **measurement-free Hexagon paper**, a partial Lean 4 formalization and numerical checks.

[Paper (PDF)](paper/measurement-free-qft.pdf) · [LaTeX source](paper/main.tex) · [Lean proofs](lean/) · [Proof map](lean/ProofMap.md) · [Numerical checks](checks/)

We show that the quantum Fourier transform on $n$ qubits can be implemented with **$\Theta(n)$ gates and no measurements** at diamond norm error $2^{-n}$. The circuit uses only Hadamard, $T$ and CNOT gates. The same bounds hold for the controlled QFT.

## Resource bounds in the paper

We count the classical bit operations needed to generate the entire gate list, including the wire indices.

| Diamond norm error | Gates | Auxiliary qubits | Classical bit operations |
| --- | --- | --- | --- |
| $2^{-n}$ | $\Theta(n)$ | $O(n)$ | $\widetilde O(n)$ |
| $n^{-c}$ for fixed $c>0$ | $\Theta(n)$ | $O(\log n)$ | $O(n\log n)$ |
| $0<\varepsilon<1$ | $O(n+\log(1/\varepsilon))$ | $O(\log(2n/\varepsilon))$ | $\widetilde O(n+\log(1/\varepsilon))$ |

Here $\widetilde O$ suppresses polylogarithmic factors. A CNOT may act on any pair of qubits. The error bound holds even when the input is entangled with a reference.

## How the construction works

We reduce the QFT to shorter transforms on overlapping pairs of blocks. Within each short transform, we arrange the couplings in two layers and implement the phases in each layer together. Averaging coherently over shifts of the input and output reduces the effect of reordering the couplings to a single scalar that we can correct.

Section I.A gives an overview of the proof, and Section I.B compares the two constructions. Section III reduces the QFT to shorter transforms, Section IV implements them and Section V derives the error and resource bounds. The constants in the unitary construction are very large. At inverse-polynomial error, the earlier adaptive circuit is simpler and more practical.

## Lean verification

At diamond error $2^{-n}$, Lean proves a lower bound of $n$ gates for both transforms. The following two upper bounds are unconditional.

| Verified construction | Gates | Auxiliary qubits |
| --- | --- | --- |
| [Subquadratic gate count](lean/UnitaryQFT/Synthesis/Subquadratic.lean) | $O(n^{\log_2 3})$ | $O(n^{\log_2 3})$ |
| [Linear workspace](lean/UnitaryQFT/Synthesis/Space.lean) | $O(n^2)$ | $O(n)$ |

Lean verifies the [linear-size binary decoder](lean/UnitaryQFT/Synthesis/LinearReadout.lean) and [cyclic checks](lean/UnitaryQFT/Product/FixedChecks.lean). The [linear gate bound](lean/UnitaryQFT/Product/FixedUpper.lean) still assumes the masking and Taylor sampling bounds in Appendices G and K. The [proof map](lean/ProofMap.md) explains both estimates and the separate question of how fast we can generate the gate list. See the [build instructions](lean/#reproducing-the-checks).

## Reproducing the paper and checks

The [source](paper/main.tex) includes the figures and bibliography. With a full TeX Live installation, run the following from this directory to generate `paper/build/main.pdf`.

```sh
cd paper
latexmk -pdf -outdir=build main.tex
```

The [eight small-instance checks](checks/README.md) test individual identities and error estimates. Run them from this directory with Python 3.10 or later and NumPy.

```sh
python3 checks/run_all.py
```
