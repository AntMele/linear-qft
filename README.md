# Linear-size quantum Fourier transforms

**Antonio Anna Mele, Jens Eisert and Lennart Bittel**

## Optimal Approximate Quantum Fourier Transform

[**Hexagon 2612.05861v2**](https://hexagonmath.org/2612.05861v2) · [PDF](hexagon-v2/paper/optimal-qft.pdf) · [LaTeX](hexagon-v2/paper/main.tex) · [Lean 4](hexagon-v2/lean/) · [Numerical checks](hexagon-v2/checks/) · [BibTeX](hexagon-v2/paper/citation.bib)

For diamond-norm error $2^{-n}$, a single unitary circuit achieves **linear gate count and logarithmic depth**. More generally, let $N=n+\lceil\log_2(1/\varepsilon)\rceil$ for $0<\varepsilon<1$. Over Hadamard, $T$ and CNOT gates, the optimal gate count is $\Theta(N)$ and the optimal depth is $\Theta(\log N)$ for $n\ge 4$. The same bounds hold for the controlled QFT.

The [v2 overview](hexagon-v2/) explains both implementations and links each result to its Lean proof. Lean verifies the simultaneous gate and depth bounds, the alternative with fewer auxiliary qubits and the optimal expected $T$-count with measurements. The quasilinear classical preprocessing bound has a written proof in the paper and remains open in the formalization.

## Approximate quantum Fourier transform with linear gate complexity

[**arXiv 2612.35432**](https://arxiv.org/abs/2612.35432) · [PDF](https://arxiv.org/pdf/2612.35432) · [Lean 4](adaptive/) · [Proof guide](adaptive/docs/ProofMap.md) · [Clifford+$T$ compilation](adaptive/prove2me/) · [Prove2Me](https://prove2.me/theorems/94621996-4c34-4d52-873a-955d017a8c30)

With intermediate measurements and classical feedforward, the adaptive circuit uses $\Theta(n)$ quantum operations and $O(\log^2 n)$ auxiliary qubits at any fixed inverse-polynomial accuracy. Its classical controller uses $O(n\log n)$ bit operations.

## Repository guide

| Folder | Contents |
| --- | --- |
| [hexagon-v2](hexagon-v2/) | Current unitary manuscript, formal proofs and numerical checks |
| [adaptive](adaptive/) | Adaptive QFT proofs, including the Clifford+$T$ compilation |
| [measurement-free](measurement-free/) | [Hexagon v1](https://hexagonmath.org/2612.05861v1), its checks and the Lean library imported by v2 |

## Reproducing the checks

Clone the entire repository. The Lean projects use relative paths to share proofs. The first run needs internet access and [Elan](https://github.com/leanprover/elan#installation) to install the pinned toolchains and dependencies. Run the commands below from the repository root.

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
