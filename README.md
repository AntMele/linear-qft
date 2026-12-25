# Linear-size quantum Fourier transforms

**Antonio Anna Mele, Jens Eisert and Lennart Bittel**

[**arXiv · Adaptive QFT**](arXiv/) · [**Hexagon · Unitary QFT**](Hexagon/) · [Reproduce the checks](#reproducing-the-checks)

## Papers and proofs

| Paper | Version | Read | Verify |
| --- | --- | --- | --- |
| [arXiv](arXiv/) | [V4 experimental](arXiv/V4_experimental/) | [Marked](arXiv/V4_experimental/paper/v4_QFT_A.pdf) · [Clean](arXiv/V4_experimental/paper/v4_QFT_A-clean.pdf) · [TeX](arXiv/V4_experimental/paper/v4_QFT_A.tex) | [Earlier Lean proofs](adaptive/) · [Checks](arXiv/V4_experimental/checks/) |
| [arXiv](arXiv/) | [V3 experimental](arXiv/V3_experimental/) | [Marked](arXiv/V3_experimental/paper/v3_QFT_A.pdf) · [Clean](arXiv/V3_experimental/paper/v3_QFT_A-clean.pdf) · [TeX](arXiv/V3_experimental/paper/v3_QFT_A.tex) | [Earlier Lean proofs](adaptive/) · [Checks](arXiv/V3_experimental/checks/) |
| [arXiv](https://arxiv.org/abs/2612.35432v2) | [V2](arXiv/V2/) | [PDF](arXiv/V2/paper/arXiv-v2-published.pdf) · [TeX](arXiv/V2/paper/main.tex) | [Lean 4](adaptive/) · [Proof map](adaptive/docs/ProofMap.md) |
| [arXiv](https://arxiv.org/abs/2612.35432v1) | [V1](arXiv/V1/) | [PDF](arXiv/V1/paper/arXiv-v1.pdf) · [TeX](arXiv/V1/paper/QFTmain.tex) | [Lean 4](adaptive/) · [Proof map](adaptive/docs/ProofMap.md) |
| [Hexagon](https://hexagonmath.org/2612.05861v2) | [V2](Hexagon/V2/) | [PDF](Hexagon/V2/paper/optimal-qft.pdf) · [TeX](Hexagon/V2/paper/main.tex) · [BibTeX](Hexagon/V2/paper/citation.bib) | [Lean 4](hexagon-v2/lean/) · [Checks](hexagon-v2/checks/) |
| [Hexagon](https://hexagonmath.org/2612.05861v1) | [V1](Hexagon/V1/) | [PDF](Hexagon/V1/paper/optimal-qft.pdf) · [TeX](Hexagon/V1/paper/main.tex) | [Lean 4](measurement-free/lean/) · [Checks](measurement-free/checks/) |

### [Approximate quantum Fourier transform with linear gate complexity](arXiv/)

For any fixed inverse-polynomial diamond-norm error, the adaptive QFT uses $\Theta(n)$ quantum operations, $O(\log^2 n)$ auxiliary qubits and $O(n\log n)$ classical bit operations. The Lean proofs cover [Theorem I.1](adaptive/LinearQFT/Paper/Main.lean) and the [Clifford+$T$ compilation in Section V](adaptive/prove2me/), which uses the [compilation theorem on Prove2Me](https://prove2.me/theorems/94621996-4c34-4d52-873a-955d017a8c30).

**[V3 experimental](arXiv/V3_experimental/)** adds a second adaptive circuit with $O(\log n)$ quantum depth and $O(n)$ auxiliary qubits at the same gate count and classical cost. See [Theorem VI.1 and Appendix E](arXiv/V3_experimental/paper/v3_QFT_A.pdf#page=22).

**[V4 experimental](arXiv/V4_experimental/)** reduces the quantum depth to $O(\log^* n)$ with $\Theta(n)$ quantum operations, $O(n)$ auxiliary qubits and $O(n\log n)$ classical bit operations on every run. See [Theorem VII.1](arXiv/V4_experimental/paper/v4_QFT_A.pdf#page=13) and the [classical runtime proof in Appendix F.6](arXiv/V4_experimental/paper/v4_QFT_A.pdf#page=34).

[V2](https://arxiv.org/abs/2612.35432v2) is the version on arXiv. V3 and V4 are working drafts. Both depth results have written proofs and [finite checks](arXiv/V4_experimental/checks/). Their Lean verification remains open.

### [Optimal Approximate Quantum Fourier Transform](Hexagon/)

For diamond-norm error $2^{-n}$, a single unitary circuit achieves **linear gate count and logarithmic depth**. More generally, let $N=n+\lceil\log_2(1/\varepsilon)\rceil$ for $0<\varepsilon<1$. Over Hadamard, $T$ and CNOT gates, the optimal gate count is $\Theta(N)$ and the optimal depth is $\Theta(\log N)$ for $n\ge 4$. The same bounds hold for the controlled QFT.

The [v2 overview](hexagon-v2/) explains both implementations and links each result to its Lean proof. Lean verifies the simultaneous gate and depth bounds, the alternative with fewer auxiliary qubits and the optimal expected $T$-count with measurements. The quasilinear classical preprocessing bound has a written proof in the paper and remains open in the formalization.

## Reproducing the checks

Clone the entire repository. Each version folder links to its Lean project. We keep the original paths for [adaptive](adaptive/), [Hexagon V1](measurement-free/) and [Hexagon V2](hexagon-v2/) so that the imports and published links continue to work. The first run needs internet access and [Elan](https://github.com/leanprover/elan#installation) to install the pinned toolchains and dependencies. Run the commands below from the repository root.

### Unitary QFT

```sh
(cd hexagon-v2/lean && lake exe cache get && ./scripts/check.sh)
```

The [v2 checker](hexagon-v2/lean/scripts/check.sh) builds the proofs, audits axiom dependencies, replays the proofs in Lean’s kernel and runs a one-qubit example. With Python 3 and NumPy, run the [19 finite checks](hexagon-v2/checks/) separately.

```sh
python3 -B hexagon-v2/checks/run_all.py
```

The [v1 build instructions](measurement-free/lean/#reproducing-the-checks) remain available for reproducing the earlier proofs.

### Adaptive QFT

```sh
./check-adaptive.sh
```

The [adaptive checker](check-adaptive.sh) needs Bash, Git, Python 3, curl and tar. On Windows, use WSL. It checks [Theorem I.1](adaptive/#verification) with Lean 4.24.0 and the [Section V compilation](adaptive/prove2me/#reproduce-the-check) with Lean 4.33.1. A successful run ends with `All adaptive QFT checks passed.`

The [experimental checks for Appendices E and F](arXiv/V4_experimental/checks/) require Python 3.10 or later and NumPy. The V4 runner includes the [V3 checks](arXiv/V3_experimental/checks/).

```sh
python3 -B arXiv/V4_experimental/checks/run_all.py
```
