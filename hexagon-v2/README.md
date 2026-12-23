# Optimal Approximate Quantum Fourier Transform

**Antonio Anna Mele, Jens Eisert and Lennart Bittel** · December 22, 2026

[**Hexagon 2612.05861v2**](https://hexagonmath.org/2612.05861v2) · [Read the paper](paper/optimal-qft.pdf) · [LaTeX](paper/main.tex) · [BibTeX](paper/citation.bib) · [Lean proofs](lean/) · [Numerical checks](checks/)

**At error $2^{-n}$, one unitary circuit achieves linear size and logarithmic depth simultaneously.** For general diamond-norm error $0<\varepsilon<1$, write $N=n+\lceil\log_2(1/\varepsilon)\rceil$. Both implementations work for the ordinary and controlled QFT over Hadamard, $T$ and CNOT gates.

| Implementation | Gates | Depth | Auxiliary qubits |
| --- | --- | --- | --- |
| [Overlapping words in parallel](lean/HexagonV2/Main.lean) | $\Theta(N)$ | $\Theta(\log N)$ | $O(N)$ |
| [Successive blocks with reusable workspace](lean/HexagonV2/Construction.lean) | $\Theta(N)$ | $O(N)$ | $O(\log(2n/\varepsilon))$ |

Both use the same short transform. The first applies it across the whole input, and the second reuses the auxiliary registers from one block to the next. The upper bounds hold for $n\ge1$. The matching gate and depth lower bounds hold for $n\ge4$ with arbitrary workspace.

## What Lean verifies

| Paper | Formal result |
| --- | --- |
| Theorem I.1 | [Simultaneous optimal size and depth](lean/HexagonV2/Main.lean#L21-L48) and [both constructions](lean/HexagonV2/Construction.lean), with joint and diamond-norm guarantees |
| Appendix A.15 | [Linear size and logarithmic depth](lean/HexagonV2/Continuous/Optimal.lean) remain optimal for $\log(1/\varepsilon)=O(n)$ even with arbitrary two-qubit gates and [free one-qubit gates](lean/HexagonV2/Continuous/Free.lean) |
| Theorem I.2 and Appendix A.16 | [Optimal expected $T$-count](lean/HexagonV2/Gates/Adaptive.lean#L24) of $\Theta(N)$ for adaptive circuits |

**Classical preprocessing.** The paper proves a deterministic quasilinear bound in Appendix A.11–A.14. Lean verifies the [executable generators](lean/HexagonV2/Uniform/Bridge.lean), the cost of [writing their output](lean/HexagonV2/Uniform/Output.lean) and several [short-word calculations](lean/HexagonV2/WordSeeds/Charges.lean). The executable generators use exhaustive search. The end-to-end classical running time in the paper remains unverified in Lean.

## Reproduce the results

From the repository root, with [Elan](https://github.com/leanprover/elan#installation) installed, run

```sh
(cd hexagon-v2/lean && lake exe cache get && ./scripts/check.sh)
```

The [Lean guide](lean/) maps the paper to the code and explains the checks. Clone the full repository because v2 imports the [adaptive](../adaptive/) and [earlier unitary](../measurement-free/lean/) libraries. The [19 numerical checks](checks/) run independently with Python and NumPy.

## Paper and citation

The [PDF](paper/optimal-qft.pdf), [source](paper/main.tex) and [citation](paper/citation.bib) are unchanged copies from [Hexagon v2](https://hexagonmath.org/2612.05861v2), published under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The first page records the use of AI, the extent of human review and the formal verification.

[Adaptive companion](https://arxiv.org/abs/2612.35432) · [Earlier unitary version](../measurement-free/) · [Repository overview](../)
