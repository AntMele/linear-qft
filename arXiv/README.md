# Approximate quantum Fourier transform with linear gate complexity

**Antonio A. Mele, Jens Eisert and Lennart Bittel** · [arXiv 2612.35432](https://arxiv.org/abs/2612.35432)

| Version | Manuscript | Proofs |
| --- | --- | --- |
| [V4 experimental](V4_experimental/) | [Marked PDF](V4_experimental/paper/v4_QFT_A.pdf) · [Clean PDF](V4_experimental/paper/v4_QFT_A-clean.pdf) · [TeX](V4_experimental/paper/v4_QFT_A.tex) | [Earlier Lean proofs](../adaptive/) · [Checks for E and F](V4_experimental/checks/) |
| [V3 experimental](V3_experimental/) | [Marked PDF](V3_experimental/paper/v3_QFT_A.pdf) · [Clean PDF](V3_experimental/paper/v3_QFT_A-clean.pdf) · [TeX](V3_experimental/paper/v3_QFT_A.tex) | [Earlier Lean proofs](../adaptive/) · [Checks for E](V3_experimental/checks/) |
| [V2 on arXiv](V2/) | [PDF](V2/paper/arXiv-v2-published.pdf) · [TeX](V2/paper/main.tex) | [Lean](../adaptive/) · [Proof map](../adaptive/docs/ProofMap.md) |
| [V1 on arXiv](V1/) | [PDF](V1/paper/arXiv-v1.pdf) · [TeX](V1/paper/QFTmain.tex) | [Lean](../adaptive/) · [Proof map](../adaptive/docs/ProofMap.md) |

At any fixed inverse-polynomial accuracy in diamond norm, all three circuits use $\Theta(n)$ quantum operations. [V2](https://arxiv.org/abs/2612.35432v2) is the version on arXiv. V3 and V4 are working drafts.

| Circuit | Auxiliary qubits | Quantum depth | Classical bit operations |
| --- | --- | --- | --- |
| Theorem I.1, original circuit | $O(\log^2 n)$ | — | $O(n\log n)$ |
| [Theorem VI.1, added in V3](V3_experimental/paper/v3_QFT_A.pdf#page=12) | $O(n)$ | $O(\log n)$ | $O(n\log n)$ |
| [Theorem VII.1, added in V4](V4_experimental/paper/v4_QFT_A.pdf#page=13) | $O(n)$ | $O(\log^* n)$ | $O(n\log n)$ |

The [classical bound for V4](V4_experimental/paper/v4_QFT_A.pdf#page=34) includes preprocessing, circuit generation and feedforward on every run. Quantum depth counts quantum layers only. The error bound applies to the channel averaged over random choices and measurement outcomes.

## Scope of verification

- [Theorem I.1](../adaptive/LinearQFT/Paper/Main.lean) covers the original adaptive circuit, the classical controller and the matching gate lower bound.
- [Section V](../adaptive/prove2me/Bridge/Main.lean) covers the gate count and error after compilation to Clifford+$T$.
- [Appendix E](V3_experimental/paper/v3_QFT_A.pdf#page=22) and [Appendix F](V4_experimental/paper/v4_QFT_A.pdf#page=28) give the depth proofs. Both have [finite checks](V4_experimental/checks/). Lean verification of Theorems VI.1 and VII.1 remains open.

Each version’s `lean` link points to the same [adaptive project](../adaptive/). Run `./check-adaptive.sh` from the repository root to reproduce both Lean checks.

[Repository home](../) · [Unitary QFT on Hexagon](../Hexagon/)
