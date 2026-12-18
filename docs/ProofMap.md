# Proof map

Target source SHA-256 `4fa6f5430378db07a5eacf943aa8f9e415aaa7f7ef8d6d140eb26108921b2489` (18 December 2026).

A claim with only a local lemma, a conditional reduction or an algorithm tested at finitely many widths is not counted as a complete theorem. Each entry below is a target until a declaration and its assumptions are listed.

| Manuscript | Obligation |
|---|---|
| II | Adaptive single-qubit Fourier measurement, modular arithmetic, phase gates |
| III.1, Appendix A | All block widths, including a short last block. Operator error at most 2π max(L−2,0) / 2ᵇ. Both injection circuits |
| IV.1 | Joint preparation guarantee, recycling and total resources |
| IV.2, Appendix B | Twirl, transition probability 12π² / 4ʷ, independent-copy relative entropy tail |
| IV.3, Appendix C | Sparse parity decoding, modular carries, bounded-degree graph construction and costs |
| IV.4 | Nondestructive check arithmetic and simultaneous correction |
| IV.5 | Joint one-round error with a reference, no independence assumption on recycled checks |
| I.1, Section V | Unhalved diamond error and simultaneous asymptotic bounds |
| I.1, Appendix D | Worst-branch linear lower bound for arbitrary adaptive implementations |
| After Section V | Separate compilation claim for outcome-dependent rotation requests |

Reference identifiers are the section and lemma numbers in the pinned source. A theorem about the unitary model alone would not establish the adaptive lower bound.

## Checked declarations

All names are relative to the namespace `LinearQFT`. External mathematical
hypotheses are listed separately from Lean's foundational axioms.

### Channels and Fourier transform

* [Basic](../LinearQFT/Quantum/Basic.lean), [Distance](../LinearQFT/Quantum/Distance.lean)
  and [Channel](../LinearQFT/Quantum/Channel.lean) define column norms,
  the operator unit ball, the trace norm by duality and finite Kraus processes.
  `Process.bind` allows a different continuation for every outcome.
  `Process.DiamondLE` tests every finite reference and every complex input
  matrix of trace norm at most one. There is no factor of one half.
* `Process.TP.contract`, `Process.DiamondLE.unitaries` and
  [`Process.DiamondLE.seq`](../LinearQFT/Quantum/Composition.lean) prove
  trace-norm contraction, the factor two for operator error, and the sum of
  channel errors under sequential composition.
* [`qft_formula`, `qft_gram`, `qft_zero`](../LinearQFT/Fourier/QFT.lean)
  give the positive exponential, unitarity, and the uniform output on zero
  for every width. [`bitsEquiv`](../LinearQFT/Fourier/Bits.lean) identifies
  residues modulo 2ⁿ with the n data bits.

### Appendix D and the lower bound of Theorem I.1

[`adaptive_lower_bound`](../LinearQFT/Bounds/Lower.lean) proves `n ≤ 2*q`
given a worst-case budget of `q` operations and unhalved diamond error strictly
below one. The local rule permits *any* branch matrix preserving all but at
most two data coordinates. This includes all the paper's elementary operations.
Auxiliary systems can change between steps. Reading out different wires for
free is excluded. Each branch has its own support bound. The
[reflection test](../LinearQFT/Quantum/Reflection.lean) sums unnormalized
branch weights, so zero-probability outcomes require no division or exception.
There is no external theorem hypothesis.

### Section II and the analytic bound in Appendix A

* [`gradient` and `χ_scaled_mul`](../LinearQFT/Fourier/Digits.lean) prove the
  product of single-qubit phase factors and the shift of a dyadic denominator.
  [`Meter.adaptive_eq`](../LinearQFT/Fourier/Measurement.lean) proves equality
  with the required Fourier measurement bra on every sequence of outcomes.
* [`Blocks.exact_step`](../LinearQFT/Blocks/Factorization.lean) and
  [`Blocks.Layout.exact_factorization`](../LinearQFT/Blocks/Layout.lean)
  prove the full factorization, including the output permutation.
  [`Blocks.retained_error`](../LinearQFT/Blocks/Truncation.lean) controls a
  single omitted phase. `Blocks.Layout.error` gives the operator bound
  2π max(L−2, 0) / 2ᵇ for the whole circuit, including one and two blocks.
* [`Blocks.Layout.target`, `count` and `linear`](../LinearQFT/Blocks/Width.lean)
  prove the specified ceiling-logarithm choice, L = ⌈n/b⌉ and b(2L−1) ≤ 3n.
  These statements concern the block operator before replacing its gates
  with the two resource injection circuits.

### Figure 2 and the assembled circuit

* [`Inject.coupling_branch`](../LinearQFT/Implementation/Injection.lean)
  derives the corrected branch operator from the two additions and the
  actual computational measurement. [`Inject.block_branch`](../LinearQFT/Implementation/Transfer.lean)
  includes the adaptive Fourier measurement and the shift by −t. The branch
  probabilities are M⁻² and M⁻²/N, respectively.
* [`Blocks.Layout.consume_exact` and `ideal_diamond`](../LinearQFT/Implementation/Circuit.lean)
  compose these circuits. The exactness relation quantifies over complete
  histories, and the diamond statement includes references.
  `consume_tp` proves trace preservation even when the supplied states
  are imperfect. Accounting for the elementary gates in each register
  operation is a separate obligation.
* [`Resource.frame_gram`, `expansion` and `parseval`](../LinearQFT/Resource/Basis.lean)
  prove that the Fourier Choi vectors form an orthonormal basis with the
  error signs and normalization used in Section IV.

### Appendix B and the probabilistic part of Lemma IV.2

* [`Resource.eigen`](../LinearQFT/Resource/Weyl.lean) and
  [`Resource.twirl_eq`](../LinearQFT/Resource/Twirl.lean) prove the
  randomization identity as a matrix equality.
* [`Resource.raw_factor` and `kept_card`](../LinearQFT/Resource/Band.lean)
  express the retained circuit in terms of omitted phases and count at most
  pw controlled phases. [`carry_tail` and `moments`](../LinearQFT/Resource/Carries.lean)
  count changed bits, including modular wraparound, and prove E[K²] ≤ 6.
* [`coefficient_bound` and `mean_shift`](../LinearQFT/Resource/PhaseError.lean)
  control the change in phase.
  [`coeff_formula` and `finite_difference_energy`](../LinearQFT/Resource/Translation.lean)
  identify the two-dimensional Fourier coefficients and prove the shift
  identity. [`transition_bound`](../LinearQFT/Resource/Transition.lean)
  gives 12π² / 4ʷ for either label and every position below p.
* [`Law.chernoff`](../LinearQFT/Probability/Chernoff.lean) proves the
  finite binary relative-entropy tail directly. [`Resource.transition_tail`
  and `Resource.bad_probability`](../LinearQFT/Resource/Batch.lean) prove the
  single-layer and whole-batch bounds. Independence is used across copies only.
  No external probability inequality is assumed.
