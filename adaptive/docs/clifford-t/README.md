# The adaptive Clifford+T compilation proof

[Read the five-page proof](../../output/pdf/Adaptive-Clifford-T.pdf) · [Lean statement](../../LinearQFT/Paper/CliffordT.lean) · [Proof map](../ProofMap.md#adaptive-compilation)

The note proves the claim following Theorem I.1. It starts from the original adaptive QFT in Section V and proves the additional gate count and error bounds needed for compilation. It requires no familiarity with Lean.

The argument in the note analyzes the distribution of recursion lengths before imposing a cutoff. Lean keeps track of the remaining budget directly. For a fixed original history with successful refinements of weights $w_j$, empty slots $e_j$ and remaining budgets $t_j$, Lean bounds the sum of the missing probability and $\sum_j w_j(5/4)^{e_j-t_j}$. Both arguments bound the probability lost to the cutoff separately on each original history.

The [addressed circuit proof](../../LinearQFT/Paper/Hardware.lean) checks the last paragraph of the argument. Each random bit costs one reset, one Hadamard and one measurement. Each of the two transfers needed to return the outputs costs three CNOTs per qubit, with a reset and a readout also charged for each transfer.

## Rebuilding the note

Use TeX Live with `latexmk`, pdfLaTeX, New PX, Source Sans Pro, Inconsolata and TikZ. The final PDF uses ReportLab for the running titles and page numbers and pypdf to preserve the hyperlinks and bookmarks. From the `adaptive` directory, in a Python environment with ReportLab 4.4.9 and pypdf 6.21.4, run

```sh
python3 docs/clifford-t/build.py
```

The generated file is `output/pdf/Adaptive-Clifford-T.pdf`. The Lean proof is checked independently by `./scripts/check.sh`.
