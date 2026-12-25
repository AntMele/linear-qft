# Adaptive QFT · V4 experimental

[**Marked PDF**](paper/v4_QFT_A.pdf) · [Clean PDF](paper/v4_QFT_A-clean.pdf) · [LaTeX](paper/v4_QFT_A.tex) · [Finite checks](checks/) · [Earlier Lean proofs](../../adaptive/)

This working draft extends [V3](../V3_experimental/). Blue lines mark Section VII, Appendix F and the corresponding changes in the rest of the paper. Red lines mark the logarithmic-depth result from V3. The version on arXiv is [2612.35432v2](https://arxiv.org/abs/2612.35432v2).

**Human understanding.** As stated in the [AI disclosure on p. 14](paper/v4_QFT_A.pdf#page=14), the corresponding authors do not yet fully understand the two low-depth constructions or their proofs.

## Theorem VII.1

For any fixed inverse-polynomial error in diamond norm, the adaptive Clifford+$T$ circuit uses $\Theta(n)$ quantum operations and $O(n)$ auxiliary qubits in **$O(\log^* n)$ quantum depth**. Here $\log^* n$ counts the base-two logarithms required to reach a value at most two.

We use the same five layers of block operations as in V3. We teleport the check interactions in parallel and measure many registers in the Fourier basis together. We also measure sums of their Fourier indices to correct errors in the individual estimates. Each successive list of sums is shorter, so we can afford more measurements per sum.

The quantum cost includes state preparation, all attempts to prepare the auxiliary registers, measurement and reset. The bounds hold on every run. The error concerns the channel averaged over all measurement outcomes and random choices. We allow all-to-all connectivity, a circuit chosen in advance for each input length and unrestricted classical processing between quantum layers. V3 retains the $O(n\log n)$ classical runtime guarantee.

## Reading the proof

| Part | Argument |
| --- | --- |
| [Section VII, p. 13](paper/v4_QFT_A.pdf#page=13) | Statement and construction |
| [Appendix F.1, p. 28](paper/v4_QFT_A.pdf#page=28) | Diamond-norm error and teleportation of the check interactions |
| [Appendix F.2, p. 29](paper/v4_QFT_A.pdf#page=29) | Parallel Fourier measurements, choice of sums and classical decoding |
| [Appendix F.3, p. 31](paper/v4_QFT_A.pdf#page=31) | Counting ones using auxiliary states with a common odd Fourier index |
| [Appendix F.4, p. 32](paper/v4_QFT_A.pdf#page=32) | Addition and counting at linear cost, including spare preparations |
| [Appendix F.5, p. 33](paper/v4_QFT_A.pdf#page=33) | Compilation of the adaptive phase gates and total error |

## Verification

The shared Lean project covers [Theorem I.1](../../adaptive/LinearQFT/Paper/Main.lean) and [the compilation result in Section V](../../adaptive/prove2me/Bridge/Main.lean). See the [proof map](../../adaptive/docs/ProofMap.md). **Theorems VI.1 and VII.1 have written proofs and finite checks. Their Lean verification remains open.** The new argument uses [Folkertsma and Speelman, Theorem 1.1](https://arxiv.org/pdf/2612.02413#page=5) for arithmetic on short words.

Run the checks for Appendices E and F from the repository root with Python 3.10 or later and NumPy.

```sh
python3 -B arXiv/V4_experimental/checks/run_all.py
```

To compile the marked PDF with TeX Live and REVTeX 4.2, run

```sh
cd arXiv/V4_experimental/paper
latexmk -pdf -outdir=build v4_QFT_A.tex
```

For the clean PDF, change the standalone `\qftchangestrue` near the top of the source to `\qftchangesfalse` and recompile.

[All adaptive versions](../) · [Unitary QFT on Hexagon](../../Hexagon/) · [Repository home](../../)
