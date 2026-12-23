# Approximate quantum Fourier transform with linear gate complexity

**Antonio A. Mele, Jens Eisert and Lennart Bittel** · [arXiv 2612.35432](https://arxiv.org/abs/2612.35432)

| Version | Manuscript | Proofs |
| --- | --- | --- |
| [V3 experimental](V3_experimental/) | [Marked PDF](V3_experimental/paper/v3_QFT_A.pdf) · [Clean PDF](V3_experimental/paper/v3_QFT_A-clean.pdf) · [TeX](V3_experimental/paper/v3_QFT_A.tex) | [Shared Lean proofs](../adaptive/) · [New numerical checks](V3_experimental/checks/) |
| [V2 submitted](V2/) | [Local PDF](V2/paper/arXiv-v2.pdf) · [Submitted TeX](V2/paper/main.tex) | [Lean](../adaptive/) · [Proof map](../adaptive/docs/ProofMap.md) |
| [V1 on arXiv](V1/) | [PDF](V1/paper/arXiv-v1.pdf) · [TeX](V1/paper/QFTmain.tex) | [Lean](../adaptive/) · [Proof map](../adaptive/docs/ProofMap.md) |

At any fixed inverse-polynomial accuracy, Theorem I.1 gives a linear gate count with $O(\log^2 n)$ auxiliary qubits. In V3, Theorem VI.1 gives a second implementation that uses $O(n)$ auxiliary qubits to achieve logarithmic quantum depth at the same gate count.

## Scope of verification

- [Theorem I.1](../adaptive/LinearQFT/Paper/Main.lean) covers the original adaptive circuit, the classical controller and the matching gate lower bound.
- [Section V](../adaptive/prove2me/Bridge/Main.lean) covers the gate count and error after compilation to Clifford+$T$.
- [Section VI and Appendix E](V3_experimental/) give the new depth result. The written proof and its finite checks are available. Lean verification of Theorem VI.1 remains open.

Each version's `lean` link points to the same [adaptive project](../adaptive/). Run `./check-adaptive.sh` from the repository root to reproduce both Lean checks.

[Repository home](../) · [Unitary QFT on Hexagon](../Hexagon/)
