# Optimal Approximate Quantum Fourier Transform

**Antonio Anna Mele, Jens Eisert and Lennart Bittel** · [Hexagon 2612.05861](https://hexagonmath.org/2612.05861v2)

| Version | Manuscript | Lean 4 | Finite checks |
| --- | --- | --- | --- |
| [V2](V2/) | [PDF](V2/paper/optimal-qft.pdf) · [TeX](V2/paper/main.tex) · [BibTeX](V2/paper/citation.bib) | [Gate count and depth](../hexagon-v2/lean/HexagonV2/Main.lean) · [Proof map](../hexagon-v2/lean/ProofMap.md) | [19 checks](../hexagon-v2/checks/) |
| [V1](V1/) | [PDF](V1/paper/optimal-qft.pdf) · [TeX](V1/paper/main.tex) | [Gate count](../measurement-free/lean/UnitaryQFT/Precision/LowerBound.lean) · [Proof map](../measurement-free/lean/ProofMap.md) | [9 checks](../measurement-free/checks/) |

V1 establishes the optimal gate count. V2 achieves optimal gate count and depth in a single unitary circuit. The [V2 formalization](../hexagon-v2/lean/) imports the [V1 library](../measurement-free/lean/), which in turn imports the [adaptive library](../adaptive/). Clone the whole repository to run the proofs.

Both versions include the optimal expected $T$-count with measurements. The full quasilinear classical preprocessing bound remains open in Lean.

[Repository home](../) · [Adaptive QFT on arXiv](../arXiv/)
