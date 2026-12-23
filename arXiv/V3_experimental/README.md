# Adaptive QFT · V3 experimental

**Working draft** · [Marked PDF](paper/v3_QFT_A.pdf) · [Clean PDF](paper/v3_QFT_A-clean.pdf) · [LaTeX](paper/v3_QFT_A.tex) · [Numerical checks](checks/) · [Shared Lean proofs](../../adaptive/)

This draft extends the [submitted V2](../V2/). Red lines in the marked PDF identify the new result and its proof. The two PDFs use the same source.

## Theorem VI.1

For any fixed inverse-polynomial diamond-norm error and all sufficiently large $n$, one adaptive Clifford+$T$ circuit achieves all four bounds.

| Resource | Worst-case cost |
| --- | --- |
| Elementary quantum operations | $\Theta(n)$ |
| Quantum depth | $O(\log n)$ |
| Auxiliary qubits | $O(n)$ |
| Classical bit operations | $O(n\log n)$ |

CNOTs can act on any pair of qubits. Measurement results can determine the next gates and their locations. Quantum depth counts preparation and measurement. Classical computation between layers is charged separately. The error bound applies to the channel averaged over all outcomes and random choices.

## Where to start

- [Section VI, pp. 12–13](paper/v3_QFT_A.pdf#page=12) shows the five layers of block operations and explains how to measure the checks from all rounds together.
- [Appendix E.1–E.2, pp. 22–25](paper/v3_QFT_A.pdf#page=22) bounds the diamond-norm error and proves that tracking corrections through later interactions preserves the output.
- [Appendix E.3–E.4, pp. 25–27](paper/v3_QFT_A.pdf#page=25) bounds the supply of rotation states and the time for a whole register, then combines the errors in Eq. (E16).

## Verification

The shared Lean proofs cover [Theorem I.1](../../adaptive/LinearQFT/Paper/Main.lean) and the [Section V compilation](../../adaptive/prove2me/Bridge/Main.lean). **Theorem VI.1 has a written proof and numerical checks. Its Lean verification remains open.** See the [proof map](../../adaptive/docs/ProofMap.md) for the earlier results.

Run the finite checks from the repository root with Python 3.10 or later and NumPy.

```sh
python3 -B arXiv/V3_experimental/checks/run_all.py
```

[Recorded results](checks/results.txt) · [Lean build instructions](../../adaptive/#verification)

To build the marked PDF with TeX Live and REVTeX 4.2, run

```sh
cd arXiv/V3_experimental/paper
latexmk -pdf -outdir=build v3_QFT_A.tex
```

For the clean PDF, change the standalone `\qftchangestrue` near the top of the source to `\qftchangesfalse` and recompile.

[All adaptive versions](../) · [Repository home](../../)
