# Proof map

Target source SHA-256 `8f5606eb22ef01b947b5d8f5e87e34b81012da2ade29b66af284456766531cd8` (18 December 2026).

The main entry point is [`optimal_approximate_qft`](../LinearQFT/Paper/Main.lean). It proves Theorem I.1 for each fixed polynomial of positive degree and positive leading coefficient. The proof includes both [the graph construction](../LinearQFT/Expanders/Family.lean) and [the bit programs](../LinearQFT/BitCode/Explicit.lean) required for the classical bounds. [`uniform_factory`](../LinearQFT/Paper/Factory.lean) uses one choice of graph and programs for all word widths, batch sizes and preparation accuracies. The separate [Clifford+T claim](../LinearQFT/Paper/CliffordT.lean) concerns the same scheduled quantum channel.

| Manuscript | Obligation |
|---|---|
| II | Adaptive single-qubit Fourier measurement, modular arithmetic, phase gates |
| [III.1, Appendix A](../LinearQFT/Paper/Implementation.lean) | All block widths, including a short last block. Operator error at most 2π max(L−2,0) / 2ᵇ. Both injection circuits |
| [IV.1](../LinearQFT/Paper/Preparation.lean) | Joint preparation guarantee, recycling and total resources |
| [IV.2, Appendix B](../LinearQFT/Paper/Raw.lean) | Twirl, transition probability 12π² / 4ʷ, independent-copy relative entropy tail |
| [IV.3, Appendix C](../LinearQFT/Paper/Recovery.lean) | Sparse parity decoding, modular carries, bounded-degree graph construction and costs |
| [IV.4](../LinearQFT/Paper/Correction.lean) | Nondestructive check arithmetic and simultaneous correction |
| [IV.5](../LinearQFT/Paper/Correction.lean) | Joint one-round error with a reference, no independence assumption on recycled checks |
| [I.1, Section V](../LinearQFT/Paper/Main.lean) | Unhalved diamond error and simultaneous asymptotic bounds |
| [I.1, Appendix D](../LinearQFT/Bounds/Lower.lean) | Worst-branch linear lower bound for arbitrary adaptive implementations |
| After I.1 and at the end of V | [Adaptive Clifford+T compilation](../LinearQFT/Paper/CliffordT.lean) and [physical gate addresses](../LinearQFT/Paper/Hardware.lean) |

The section and lemma numbers refer to the source above. [`paper_statement`](../LinearQFT/Paper/Statement.lean) gives a single statement with the resource bounds, the error guarantee and the separate compilation result. It bounds every physical history of the original circuit from above, exhibits a history of positive probability on the zero input requiring at least $n/2$ quantum operations, and proves the same worst-case lower bound for any adaptive implementation at this accuracy.

## Checked declarations

All names are relative to the namespace `LinearQFT`. The proof uses the standard foundations of Lean and Mathlib. The individual lemmas often take a graph family as an input so that they can also be used with other constructions.

### Channels and Fourier transform

* [Basic](../LinearQFT/Quantum/Basic.lean), [Distance](../LinearQFT/Quantum/Distance.lean)
  and [Channel](../LinearQFT/Quantum/Channel.lean) define column norms,
  the operator unit ball, the trace norm by duality and finite Kraus processes.
  `Process.bind` allows a different continuation for every outcome.
  `Process.DiamondLE` tests every finite reference and every complex input
  matrix of trace norm at most one. There is no factor of one half.
* [`NormCheck.standard`](../LinearQFT/Quantum/TraceNorm.lean) proves that the dual bound is equivalent to $\operatorname{tr}\sqrt{X^\dagger X} \le d$, including singular $X$.
  [`operator_error_iff`](../LinearQFT/Quantum/Standard.lean) identifies the operator bound with Mathlib's Euclidean operator norm.
  [`Process.TP.channel`](../LinearQFT/Quantum/Preservation.lean) proves trace preservation and complete positivity.
  [`Process.diamond_le`](../LinearQFT/Quantum/Diamond.lean) identifies the error bound with the supremum of the output trace norms over all tests.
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
The [probability bound](../LinearQFT/Bounds/Probability.lean) gives the projection argument directly. On the zero input, the projection onto the ideal output succeeds with probability at least $1-\varepsilon/2$. Each branch using fewer than $n/2$ operations contributes at most half its probability to this test. Consequently, the total probability of those branches is at most $\varepsilon$.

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

### Appendix C and recovery in Lemma IV.3

* [`Graph.incidence`](../LinearQFT/Decoder/Graph.lean) and
  [`Graph.progress`](../LinearQFT/Decoder/Progress.lean) prove the
  singleton-neighbor argument at expansion 7/8. A strict majority flip lowers
  the number of unsatisfied checks even if the chosen bit was correct.
* [The worklist](../LinearQFT/Decoder/Stack.lean) starts with every bit.
  A flip queues only bits meeting one of its checks. Duplicate entries are
  allowed. [`Graph.binary_worst_case` and `Graph.binary_correct`](../LinearQFT/Decoder/Binary.lean)
  prove termination on every syndrome, at most h flips, at most
  m + dΔh stack visits, and recovery under the stated sparsity condition.
* [`Graph.stream_correct`](../LinearQFT/Decoder/Carry.lean) proves the
  measured syndrome identity including modular wraparound.
  [`Graph.stream_invariant` and `Graph.stream_bounds`](../LinearQFT/Decoder/Streaming.lean)
  prove recovery of every prefix and bounded carries even on failure.
* [`Code.recover`](../LinearQFT/Decoder/Family.lean) is the recovery theorem
  for an arbitrary check matrix satisfying the expansion and degree conditions.
  Equality at the threshold τm is included. [`four_expands`](../LinearQFT/Decoder/Padding.lean)
  proves the reduction to exactly m/4 rows, including disjoint copies and padding.

**Choice of graph.** [`Decoder.Family`](../LinearQFT/Decoder/Family.lean) specifies the graphs before padding. The manuscript appeals to [Golowich, Theorem 2, Remark 10 and Claim 15](https://arxiv.org/abs/2306.07551v2)
with [O'Donnell and Pratt, Theorem 42, part 1](https://doi.org/10.4230/LIPIcs.CCC.2022.18).
We prove the required properties directly with [a different base graph](#a-self-contained-construction-for-appendix-c). The four-copy construction, the threshold μ/(4(d+1)) and the bound on the first admissible size above a given target hold for any family meeting the specification.

### Figures 3–5 and Lemmas IV.4 and IV.5

* [The additions](../LinearQFT/Factory/Edges.lean) and
  [their two-register invariant](../LinearQFT/Factory/Interaction.lean)
  keep the data labels unchanged and transfer a sum to the check.
  [The two passes](../LinearQFT/Factory/Network.lean) use disjoint sets of
  checks. The sign of the second sum follows from exchanging the registers.
* [Readout](../LinearQFT/Factory/Readout.lean) proves that each measurement
  with nonzero amplitude reports the required difference.
  [Correction](../LinearQFT/Factory/Correction.lean) depends only on the
  measured values. [Ideal correction](../LinearQFT/Factory/Ideal.lean)
  proves exact recovery on the sparse event. All branches are retained.
* [Fresh preparations](../LinearQFT/Factory/Fresh.lean) randomize the raw
  states with actual uniform coins. The proof of `round_ensemble`
  identifies the resulting density matrix with the average over the hidden
  error labels. Those labels are never supplied to the algorithm.
* [One round](../LinearQFT/Factory/Round.lean) proves the existence of the
  fixed bandwidth and the positivity of the relative-entropy exponent κ.
  `round_error` bounds the outgoing trace error by d + 4p exp(−mκ) when
  the incoming distance from ideal checks tensored with a reference is at
  most d. The real input may have arbitrary correlations.

### Interleaving, joint preparation and the accuracy in Section V

* [The consumer interface](../LinearQFT/Stream/Consumer.lean) accepts a
  physical resource register, even if it is entangled with the data.
  [The split](../LinearQFT/Stream/Split.lean) and
  [delivery](../LinearQFT/Stream/Delivery.lean) retain both check registers.
  [`Factory.interleaved_error`](../LinearQFT/Stream/Execution.lean) proves
  diamond error at most 4Bp exp(−mκ) for **any** sequence of at most Bm/2
  trace-preserving consumers. This proves accuracy directly for the order
  used by the algorithm. It also covers a partial last batch.
* [Batch selection](../LinearQFT/Factory/Size.lean) verifies B = ⌈2Q/m⌉,
  Bm ≤ 2Q+m and the error budget for the first admissible size meeting both
  thresholds in the paper. [`Setup.execute`](../LinearQFT/Factory/Execute.lean)
  switches to individual exact preparations at small widths.
* [`Factory.joint_preparation`](../LinearQFT/Factory/Preparation.lean)
  proves the joint trace-norm guarantee of Lemma IV.1. The consumers
  simply store the delivered pairs in distinct output registers.
* [Physical inputs to Figure 2](../LinearQFT/Implementation/Slots.lean)
  specialize those same consumers to block transforms and couplings.
  [`schedule_length` and `finish_exact`](../LinearQFT/Implementation/Schedule.lean)
  prove that the schedule consumes 2L−1 pairs and realizes the truncated
  transform on the input wires after a single final permutation.
* [`finite_accuracy`](../LinearQFT/Implementation/Adaptive.lean) proves
  trace preservation and unhalved diamond error at most ε/2 for the
  concrete interleaved channel for every n ≥ 1 and 0 < ε ≤ 1. This includes
  the ε/8 operator-error allowance for truncation and the ε/4 allowance for
  preparation. The remaining ε/2 is reserved for compilation.

The last four results use `Factory.Setup`, which is constructed from
`Decoder.Family` alone by `Factory.Setup.ofFamily`. No guarantee about the
accuracy of the factory or the supplied resources is a hypothesis.
These are accuracy results. Establishing the resource bounds requires a
separate analysis of the operations realizing this channel.

### Coherent gate decompositions and physical wires

* [Register coordinates](../LinearQFT/Circuit/Register.lean) identify the
  physical bits of each register. `Wiring.positions` proves that every
  change of layout used in these rules is a permutation of the bits.
  [The gate model](../LinearQFT/Circuit/Gates.lean) starts with H, X,
  CNOT and exact dyadic one-qubit phase gates. The rule for temporary
  wires charges for resetting them and requires that they return to zero.
  [Reversal](../LinearQFT/Circuit/Inverse.lean) preserves both costs.
* [Controlled phases and Toffoli](../LinearQFT/Circuit/Controlled.lean)
  use at most five and nineteen elementary gates, respectively.
  The latter uses dyadic denominator exponent at most three.
  [The carry identity](../LinearQFT/Circuit/Half.lean) and
  [ripple-carry circuit](../LinearQFT/Circuit/Adder.lean) prove addition
  and subtraction modulo 2ᵖ with one carry qubit, restored at the end,
  and at most 42p+1 operations. These are sufficient bounds, not claims
  about minimal gate counts.
* [Copying selected bits](../LinearQFT/Circuit/Projection.lean) and
  [modular operations](../LinearQFT/Circuit/Modular.lean) cover shifts,
  addition from padded registers, gradients, twirling and correction.
  [The addend proofs](../LinearQFT/Circuit/Inputs.lean) verify that the
  high bits of the suffix suffice in the physical coupling.
* [Coherent arrays](../LinearQFT/Circuit/Parallel.lean) reuse the same
  temporary wires. [Choi preparation](../LinearQFT/Circuit/Choi.lean)
  costs at most (5w+2)p gates per raw vector after initialization and
  (5w+96)p including randomization for p ≥ 1 and fixed sampled bits.
  [The syndrome network](../LinearQFT/Circuit/Network.lean) costs at
  most dm(84p+2) operations per pass.
* [Routing](../LinearQFT/Circuit/Routing.lean) proves that a permutation
  of n wires takes at most 3n CNOTs, including for the short last block.

### Finite resources of the adaptive circuit

* [The readout rule](../LinearQFT/Circuit/Readout.lean) is a product of
  one-qubit rows. It requires a bijection of measured wires, a time for
  each bit, and proofs that the local gates depend only on earlier bits.
  The orthogonality proof uses the first bit where two outcomes differ.
  [Fourier readout](../LinearQFT/Circuit/FourierReadout.lean) satisfies
  this rule with a phase and a Hadamard before each measurement.
* [`Program P F g s r`](../LinearQFT/Circuit/Program.lean) certifies
  the Kraus family F with at most g elementary operations, s live qubits
  including data, r fair bits, and phase exponents bounded by P.
  All continuations use a common budget. Naming outcomes differently
  requires a bijection preserving each Kraus operator.
  [Program rules](../LinearQFT/Circuit/Operations.lean) and
  [measurements](../LinearQFT/Circuit/Measurements.lean) compose these
  certificates.
* [Figure 2](../LinearQFT/Circuit/Injection.lean) uses at most 150p
  elementary operations per consumer and 5p qubits beyond the data,
  including the resource itself.
  [`Program.swap_read`](../LinearQFT/Circuit/Measurements.lean) explicitly
  exchanges the temporary output with the data before measuring the old
  input. The three CNOTs per transferred bit are included in this budget.
  [Figures 4 and 5](../LinearQFT/Circuit/Syndrome.lean)
  and [the round](../LinearQFT/Circuit/Round.lean) include both correction
  passes, every measurement, all resets and 2mp independent fair bits.
* [Delivery](../LinearQFT/Circuit/Delivery.lean) and
  [execution](../LinearQFT/Circuit/Execution.lean) account for the unused
  copies in the final batch. The live space above the data is bounded by
  3mp+3p for the whole streaming computation.
* [`Circuit.preparation_program` and `Circuit.finite_quantum`](../LinearQFT/Circuit/Bounds.lean)
  certify the same programs used in the trace and diamond error proofs.
  With Q = 2L−1, p = 2b, and m selected by the factory, the latter bound
  is 2(5w+172d+235)(Q+m)p + 6mp² + 3n operations, including the final
  permutation. These lemmas use only the expansion and degree conditions. The controller also needs the time bounds for computing the graph.

### Inverse-polynomial accuracy and asymptotic quantum bounds

* [Bit lengths](../LinearQFT/Scaling/Length.lean) and
  [parameter bounds](../LinearQFT/Scaling/Parameters.lean) give
  p,m = O(log n) and Qp ≤ 6n whenever ε ≥ n⁻ᵈ and ε < 1, for fixed d.
  [The finite inequalities](../LinearQFT/Scaling/Quantum.lean) bound
  the quantum cost and number of fair bits by constant multiples of n,
  the auxiliary qubits by a constant times (⌊log₂ n⌋+1)² and the
  dyadic precision by a constant times ⌊log₂ n⌋+1.
* [`quantum_inverse_polynomial`](../LinearQFT/Scaling/Optimal.lean)
  combines accuracy, the quantum and auxiliary space bounds and the
  matching lower bound for all sufficiently large n, at the reciprocal
  of any fixed real polynomial of positive degree and positive leading
  coefficient. The family of graphs is an explicit input to the upper
  bound. The [controller proof](../LinearQFT/Paper/Main.lean) adds the classical time bound.

### Bit complexity of the two decoders

* The [expressions](../LinearQFT/RAM/Expression.lean) and
  [commands](../LinearQFT/RAM/Commands.lean) form a bounded-word
  random-access language. Its syntax is fixed independently of the input
  length. There is no expression for evaluating an arbitrary Lean function.
  `Cmd.ops` counts word operations including reads, writes, both branches
  and all loop iterations. `Cmd.bitOps` charges 64 times the word length
  for each such operation. This is a conservative cost model for addressed
  word operations, not a gate count for a physical CPU.
* [The binary program](../LinearQFT/Classical/Binary.lean) stores the list
  from Appendix C as a stack. It rescans the
  d incident checks when popping a candidate. Its
  [step](../LinearQFT/Classical/Visit.lean) and [full execution](../LinearQFT/Classical/Worklist.lean)
  refine the mathematical worklist for every syndrome. The word cap is
  sufficient even with duplicate entries on the stack.
* [The streaming program](../LinearQFT/Classical/Stream.lean) uses one
  bit position at a time. [`stream_spec`](../LinearQFT/Classical/Streaming.lean)
  proves exact agreement with `Graph.decode` even for invalid input.
  [Subtraction](../LinearQFT/Classical/Subtract.lean) uses a single
  borrow bit per check. [`decoder_spec`](../LinearQFT/Classical/Correction.lean)
  identifies the two output arrays with `Factory.estimate`, the correction
  used on the actual measurement branch.
* [`recovery_with_cost` and `estimate_with_cost`](../LinearQFT/Classical/Time.lean)
  bound this program by `decoderFactor d D * (m*p) * bits (m*p+2)`
  bit operations. The cost follows from the syntax of the same program
  and includes the cases where recovery fails. These statements require
  the stored adjacency tables and the arrays of input bits.

### Building the stored graph and issuing the interactions

* [The four-copy program](../LinearQFT/Tables/Four.lean) translates source
  columns to their disjoint intervals. [Row construction](../LinearQFT/Tables/Columns.lean)
  scans the columns, appending each incident message to its checks.
  [The neighborhood pass](../LinearQFT/Tables/Neighbors.lean) sends a message
  to every other message sharing a check, including itself. The scan order
  allows [constant-time duplicate suppression](../LinearQFT/Tables/Push.lean).
* [`build_spec`](../LinearQFT/Tables/Build.lean) proves that these routines
  produce every adjacency array required by the decoder, starting with just
  the unpadded source columns and height. [`build_ops` and `listing_spec`](../LinearQFT/Tables/Time.lean)
  give 59 + 437h + 764hd + 336hdΔ word operations for this conversion,
  and identify the emitted list with the actual syndrome extraction network.
  One pass through this list has dm pairs.

### Graph interface and total decoding work

[`Decoder.Explicit`](../LinearQFT/External/Expanders.lean) adds two fixed
[finite machines](../LinearQFT/External/BitMachine.lean) to a `Decoder.Family`.
One reports the two dimensions from the graph index. The other reports the
k-th neighbor of a vertex in the unpadded graph. Both must halt within a
fixed polynomial in the bit length of the graph size. [`BitCode.construction`](../LinearQFT/BitCode/Explicit.lean) supplies a graph family with both machines and their time bounds.

* `find_correct` proves that the finite search selects the first admissible
  size. `tables_correct` proves that querying those machines and running
  the builder produces the tables for exactly that graph.
  [`graph_time`](../LinearQFT/External/Time.lean) bounds the precomputation
  by C m (bits (m+2))ᵉ for constants independent of the target size.
* [The input and output convention](../LinearQFT/Classical/Execute.lean)
  maps the physical records into the program and reads back the two
  correction labels. [`modular_recovery`](../LinearQFT/Classical/Batch.lean)
  combines the matrix construction, the inclusive sparsity guarantee,
  recovery, and worst-case time. `batch_agrees` links the same tables to
  the interactions and corrections in the factory.
* `factory_time` includes the graph construction once, accounts for two
  passes through the interactions per batch, and includes partial batches.
  [`Scaling.decoding_time`](../LinearQFT/Scaling/Classical.lean) bounds
  this work by a constant times n bits(bits(n)) under the parameters of
  Section V. Generating elementary gate instructions is separate.

### Integer-only schedule for the time bound

The earlier `finite_accuracy` theorem uses the exact real ceilings in
the paper. To make uniformity explicit, the
[integer version](../LinearQFT/Uniform/Partition.lean) takes a fixed d
with ε ≥ n⁻ᵈ. It uses b = min(n,(d+8) bits(n)) and the first allowed
batch above a fixed integer multiple of bits(n). Only constants depend
on the accuracy class and the graph family. The block count and the
round count use integer ceiling division.

[`scheduled_accuracy`](../LinearQFT/Uniform/Accuracy.lean) proves the same
ε/2 guarantee for these conservative parameters. [`integer_bounds` and
`actual_decoder`](../LinearQFT/Uniform/Results.lean) prove the simultaneous
quantum, qubit, random-bit and decoding bounds and identify the lookup
tables and correction result on every record. These are two parameter
choices for the same construction.

### Physical instructions for reversible gates

The `Assembly` directory adds a second, more detailed certificate to the register-level proofs in `Circuit`. A `Pulse` records a physical location and, for a rotation, the actual dyadic numerator and denominator exponent. A `View` must preserve the address of every bit. `Emit.fits` proves that a coherent tape on a valid input frame stays inside the live and allocated positions, that its CNOTs use distinct wires, and that every phase numerator is in range.

`cp_correct`, `toff_correct`, `add_correct` and `sub_correct` verify the instruction sequences against their full matrices. The last two use a single reset carry, visit low to high bits and then return in reverse order, and restore the carry. The lengths are 5, 19, and `42p+1` for either arithmetic operation. The ripple circuit uses at most three bits of angular precision.

### Address generation in the resource factory

`Assembly.Projects` identifies the exact address or fixed bit copied into each position. The padding register is erased coherently. `shift_numerator` proves that a shifted, truncated word gives the right phase numerator. `phases_exact` and `phases_nodup` verify a loop over `p · w` candidates for Figure 3. `fresh_correct` includes the twirl, and `fix_group_correct` implements both corrections on every copy.

In `Assembly/Network.lean`, `listing_correct` turns the edge list into the two arithmetic operations per edge in Figure 5. The tape is emitted in reverse list order because the next matrix multiplies on the left. The agreement of the concrete list with this proof is the third conclusion of `Uniform.actual_decoder`.

### Adaptive traces

`Assembly/Readout.lean` proves that at step `i` the controller rotates wire `p−1−i` using just the `i` low bits already measured. In the check register it reads the first halves in the computational basis and visits the second halves in the verified order. `Ordered.causal` constrains the actual instruction lists.

`Exec` gives the semantics of these physical tapes, indexed by input and output frames and by the free wire sets before and after each operation. `Exec.safe` proves that the total set of positions is unchanged, all outputs are disjoint, and the instructions are well formed on all outcomes. `round_correct` links the traces to the Kraus operators of an entire round. The only input to its correction function is the measured record and the RAM tables. The length bound here also counts the fair coins.

### Recycling and consumption

`Assembly/Allocation.lean` reserves two banks of `2h` checks, `2h` delivery pairs and three temporary registers, where `m = 4h`. The two check banks alternate. `pool_card` counts exactly `3mp + 2p + 1` auxiliary qubits and `short_address` bounds all address fields. `block_correct` and `couple_correct` handle both operations of Figure 2, including projected operands, outcome-dependent angles and restoration to the input wires. `Aligned.schedule` associates one physical job with each abstract consumer.

`run_correct` verifies the whole adaptive stream on the same positions, including reset, recycling, partial final batches and the last checks. `run_budget` bounds the length of every resulting tape by the sum of the gate and fair-bit bounds already established for this schedule.

### Output ordering and instruction lengths

`routing_correct` proves that reversing the bits in each block and then reversing the full register implements the final permutation, including a short last block. Each exchange uses three CNOTs, with at most `3n` CNOTs in all.

`Assembly.encoded_schedule` checks the same `Uniform.channel` as `Uniform.integer_bounds`. The output is on the original input wires. On every branch the length is linear in `n`, the auxiliary pool is finite and of size at most `spaceFactor · bits(n)²`, and the angle exponent is at most `2b+1`. The fixed-width encoder uses two four-bit tags, a three-bit opcode, a result bit and four logarithmic-width fields. Every tape round-trips through the encoder and decoder, using at most `outputFactor · n · bits(n)` bits. This is a bound on the size of the instruction record. The time to compute it is a separate question.

### Generating coherent gates with a fixed program

`Control/Word.lean` and `Control/Kernel.lean` specify the operations available to the controller. `Writes` requires one finite syntax tree and one cost constant to work for the whole family of inputs. Address computation, loop tests and generation of individual pulses contribute to the cost. The reverse compiler reverses loop direction and individual operations without buffering an instruction list.

`Writes.adder` and `Writes.subtract` generate the ripple circuits in linear word time. `Writes.fresh` generates the coherent operations for one randomized resource in time proportional to `p(w+1)+1` from its two sampled words. Taking the full bandwidth gives the quadratic cost for initial checks.

### Computing the next instruction from the outcomes

`Control/Pass.lean` proves that two descending loops read exactly the graph entries used by the quantum circuit. `Control/Packing.lean` proves that the two packed words of each outcome are recovered without loss. `Control/Product.lean` implements multiplication by a shift and an optional addition for each bit of the first factor.

`Control/Script.lean` gives the semantics of the adaptive controller. The input to a feedback block consists of the bits read by the corresponding scan. The decoder takes its two latest measurement rows and the precomputed graph table. `Drives` requires equality of the possible records and a uniform bound on the worst-case number of word operations. The supremum over replies in the definition of `steps` is used only to bound this cost. The controller performs a single run.

### Full instruction schedule

`Control.RoundArgs.round` controls the two physical syndrome passes, keeps the first result for the second pass, calls the RAM decoder, then produces the correction instructions. `Control.Drives.transform` handles both measurements of a block transform. The two procedures are combined by `Control.RoundArgs.full`.

At job index `k` the remaining width is `n − b⌊k/2⌋`. A bit of the index selects the transform or coupling. `job_eq` proves that this gives exactly the recursive list in the quantum proof. This avoids traversing earlier jobs to get to the current one. `dispatch_eq` treats the unused positions in the final batch. `stages` checks the bank swap between rounds. `Control.cost` bounds all these loops by a constant times `n` word operations once the five parameter words and graph table are available.

### Theorem I.1 with the classical cost

* [The graph program](../LinearQFT/Control/Graph.lean) retains only two finite transition tables and six integers from the graph construction. [The controller header](../LinearQFT/Control/Header.lean) computes all five parameter words and calls this program from the sole input `n`. The two divisions are proved correct by reduction to repeated subtraction.
* [The word bound](../LinearQFT/Control/Size.lean) accounts for subexpressions, counters, indices, the decoder cap and the packed feedback words. [`Control.generate`](../LinearQFT/Control/Controller.lean) gives one controller for all sufficiently large widths, with linear word count after preprocessing, logarithmic word width and total bit time at most `c n bits(n)` including preprocessing.
* [`Script.causal`](../LinearQFT/Control/Causality.lean) proves that the first difference between two possible tapes is the answer to the same read or toss. [`no_extra_branches`](../LinearQFT/Control/Complete.lean) proves equality of the controller records and the physical circuit histories. Every sequence of replies determines a unique history, including a sequence whose probability is zero.
* [`controller_schedule`](../LinearQFT/Paper/Main.lean) retains the scheduled channel and the chosen graph, so that [`paper_statement`](../LinearQFT/Paper/Statement.lean) can apply the compiler to that channel and bound both errors by $\varepsilon/2$ each.
* [`optimal_regime` and `optimal_approximate_qft`](../LinearQFT/Paper/Main.lean) combine these statements. The quantifiers choose a finite controller and constants before the universal quantifier over all sufficiently large input widths. The hypothesis covers every fixed reciprocal of a positive-degree real polynomial with positive leading coefficient. More generally, the error may vary subject to an eventual inverse-polynomial lower bound and `0 < ε < 1`.

The finite cost model is the random-access model used in the paper. It charges for arithmetic on the full word width.

### Lower bound for the physical instruction set

[`Physical.lower`](../LinearQFT/Bounds/Physical.lean) works directly with the addressed `Exec` semantics used in the upper bound. Each nonzero branch matrix element preserves the value on every untouched wire. On the all-zero input, each branch of fewer than `n/2` quantum operations therefore has at least one zero output bit. The bit may depend on the branch. Thus the branch has squared overlap with the ideal uniform state at most half its weight. Summing this bound over the branches gives the separating test. Tosses of classical coins are free in this bound.

### Appendix C in bits

[`modular_recovery_with_space`](../LinearQFT/Paper/Decoding.lean) adds the storage guarantee. The mutable rows in [`Memory/Rows.lean`](../LinearQFT/Memory/Rows.lean) have finite width independent of `p`. [`finite_stores`](../LinearQFT/Memory/Invariant.lean) proves that each intermediate store fits, including those inside the worklist loop. [`tables`](../LinearQFT/Memory/Graph.lean) gives an explicit rectangular representation of the read-only lists.

[`packed_eq`](../LinearQFT/Memory/Sheets.lean) proves equality to the RAM decoder for both measurement records on every input. We keep the preceding column, carries and a single incoming column, and write each output column once. The measurement record, syndromes and output labels occupy 14hp bits for m = 4h. [`storage_bits`](../LinearQFT/Memory/Space.lean) and [`space_bound`](../LinearQFT/Memory/Cost.lean) include the two buffers, the graph, two banks of scratch rows and scalar registers in the total O(mp + m log(m+2)) bits. The two passes fit the previous worst-case operation budget.

[`compactCompute`](../LinearQFT/Memory/Feedback.lean) is the function used both by the instruction generator and by the branch tapes specifying the physical correction circuit. The controller caps each scan's width and row count by the header width. [`Plan.ofSetup`](../LinearQFT/Control/Plan.lean) proves that both maxima already fit this width, so the caps do not truncate the instructions.

### Classical workspace in Section V

[`Script.frame_bound`](../LinearQFT/Workspace/Support.lean) bounds the number and width of all live rows of a fixed controller, including the loop counters. [`finite_stack` and `reply_space`](../LinearQFT/Workspace/Encoding.lean) bound the storage for a frame and an incoming reply. [`decoder_storage`](../LinearQFT/Workspace/Calls.lean) bounds the maximum storage over all decoder calls. The graph occupies at most the space charged for its preprocessing, which [`graph_storage`](../LinearQFT/Workspace/Header.lean) bounds by a constant times bits(n)². [`Controller.WorksIn`](../LinearQFT/Workspace/Controller.lean) combines the budgets for the same controller used in Theorem I.1. As in the manuscript the instruction stream is output, so the computer need not store the full gate list.

### Individual lemmas and consequences

* [`imperfect_states`](../LinearQFT/Paper/Raw.lean) combines the physical circuit, the randomized ensemble, both transition bounds and the relative-entropy tail of Lemma IV.2. The elementary cost bound is $103wp$, including the two input registers.
* [`recovery_from_modular_syndromes`](../LinearQFT/Paper/Recovery.lean) states Lemma IV.3 with a binary matrix $H$ and a single program for all $p$. [`Graph.multiply`](../LinearQFT/Paper/Matrix.lean) proves that multiplication by $H$ over $\mathbb Z/2^p\mathbb Z$ agrees with summing the labels in each stored row. The time bound precedes any sparsity condition.
* [`ideal_checks` and `one_round`](../LinearQFT/Paper/Correction.lean) combine Lemmas IV.4 and IV.5 with their gate and decoding costs. Both use the graph programs supplied by [`BitCode.construction`](../LinearQFT/BitCode/Explicit.lean). The second inequality holds with an arbitrary finite reference system and an arbitrary joint input matrix, so it includes correlated inputs.

* [`Blocks.Layout.implementation`](../LinearQFT/Paper/Implementation.lean) isolates Lemma III.1. The input includes the resource registers. For b ≤ n, the consumer uses at most 903n elementary operations and 6b extra qubits. Its action with the ideal resources has diamond distance zero from the block approximation. The bound includes the final permutation.
* [`choi_preparation`](../LinearQFT/Paper/Preparation.lean) gives Lemma IV.1 for arbitrary positive Q and p, including joint error, the logarithmic batch bound, the initial checks, unused copies and the classical work for constructing and using the checks.
* [`replacement_statistics`](../LinearQFT/Paper/Reuse.lean) proves the rε trace bound and the rε/2 bound on total variation in the introduction. [`Density.statistics`](../LinearQFT/Quantum/Density.lean) verifies that the output probabilities of a measurement sum to one on a density matrix.
* [`Density.tensor_left` and `resource_error`](../LinearQFT/Paper/Reference.lean) prove the tensor identity and contractivity argument in Section V for a mixed input that can include an arbitrary reference. The main proof additionally treats the interleaved implementation directly.
* [`arbitrary_accuracy_real`](../LinearQFT/Accuracy/Arbitrary.lean) proves the discussion's O(n + log³(n/ε)) gate and O(log²(n/ε)) auxiliary bounds for exact single-qubit rotations. [`example_linear`](../LinearQFT/Accuracy/Example.lean) specializes to ε = 2^(−n^(1/3)) and gives linear gate count and O(n^(2/3)) auxiliary qubits. These results concern quantum cost.

### Adaptive compilation

[The proof in mathematical notation](../output/pdf/Adaptive-Clifford-T.pdf) starts from Section V. [The source notes](clifford-t/) explain the equivalent estimates used in Lean and in the PDF.

The introduction cites [Zhang et al., §2 and §4](https://arxiv.org/pdf/2609.39092). We treat adaptive choices explicitly. [`Discrete`](../LinearQFT/Compiler/Basis.lean) counts H, T and CNOT. [`Runtime`](../LinearQFT/Compiler/Runtime.lean) additionally charges initialization, readout and fair coins and keeps a separate cost for each complete history. [`Valid.bind`](../LinearQFT/Compiler/Bind.lean) composes the bound on the failed mass and the exponential moment separately for each ideal outcome. [`Rotations.program`](../LinearQFT/Compiler/Reduction.lean) reduces compilation of the adaptive circuit to implementing dyadic rotations, including the rotations chosen during a [causal readout](../LinearQFT/Compiler/Scanner.lean). The initial phase states and the stopping rule are accounted for below.

[`Phases.step`](../LinearQFT/Compiler/Step.lean) checks both outcomes of [injection](../LinearQFT/Compiler/Inject.lean) and the [refill circuit](../LinearQFT/Compiler/Refill.lean), using a catalytic qubit and one spare per angle. The recursion acts on the complement of the active pair. [`all_rotations`](../LinearQFT/Compiler/Dyadic.lean) proves that a pool with P·2ᵘ slots suffices for all dyadic rotations of precision P, even when the choice is made online. Each rotation increases the exponent in the moment bound by at most k whenever P ≤ k·u.

### A self-contained construction for Appendix C

The proof of [`Seed.family`](../LinearQFT/Expanders/Family.lean) gives an alternative way of meeting the graph requirements. It uses the local construction of [Golowich, Sections 3 and 4](https://arxiv.org/pdf/2306.07551) with a different base graph. In particular we do not need to formalize high-dimensional expanders.

* [`poincare`](../LinearQFT/Expanders/Energy.lean) and [`contract`](../LinearQFT/Expanders/Mixing.lean) prove a uniform spectral gap on the binary torus by Fourier analysis. This is a variant of the Margulis–Gabber–Galil construction. For background on the Fourier argument see [Lee, *On expanders from the action of GL(2,ℤ)*](https://homes.cs.washington.edu/~jrl/papers/pdf/margulis.pdf). We use two translations, four positive shears and two holding moves. The two shears in each direction have slopes 3 and 6. [`disjoint_images`](../LinearQFT/Expanders/Escape.lean) proves that each low nonzero frequency can be sent to two different frequencies without overlap.
* A column specifies a point and 32 independent walks of a fixed length r starting at that point. Each endpoint, together with its walk position, has a copy of the same small check graph. [`Local.enough`](../LinearQFT/Expanders/Local.lean) proves that an appropriate fixed table exists by finite counting. The choice of this table precedes the choice of the input width.
* [`total_load`](../LinearQFT/Expanders/Light.lean) bounds the number of incidences at endpoints where the local expansion guarantee might fail. At least 30 out of the 32 incidences per column qualify on average. Each such incidence contributes at least 30 checks on average. Thus [`reach_lower`](../LinearQFT/Expanders/Raw.lean) gives at least 900s distinct checks for a small set of s columns. With degree 1024, the required bound is 896s. The size ratio is exactly 4. The proof makes no claim that these constants are practical.
* [`quantum_unconditional` and `recovery_unconditional`](../LinearQFT/Paper/Quantum.lean) use only the graph properties. These statements separate the quantum bounds and correctness of the modular decoder from the cost of computing the graph. [`Seed.entry`](../LinearQFT/Expanders/Sorted.lean) identifies the sorted neighbor queried by the classical controller.

### Compiling with imperfect phase states

[`Valid.compile`](../LinearQFT/Compiler/Diamond.lean) bounds the diamond error of the adaptive circuit, including every exhausted run and the error in the initial phase states. For each ideal measurement history we subtract the same successful Kraus contribution from both channels. The two residual maps have equal trace on every input, which gives the error bound with arbitrary references.

[`prepare_cat`](../LinearQFT/Compiler/SingleState.lean) constructs one phase state from H, T and CNOT with resets and measurements. A [comparison circuit](../LinearQFT/Compiler/Table.lean) realizes the rounded real and imaginary parts as signed averages. [Normalizing](../LinearQFT/Compiler/Normalize.lean) the heralded state costs at most a factor four in vector error. The success probability is at least 1/16. [Stopping after 16w attempts](../LinearQFT/Compiler/Tail.lean) gives diamond error at most $18/2^w$ for at most $100000(w+1)^2$ operations when $w\ge 3$. The latter constant is a convenient upper bound.

[`Phases.prepare`](../LinearQFT/Compiler/Initialize.lean) composes the individual approximations with a reference, so it remains valid on entangled inputs. With $P$ phase bits, chunks of $u$ bits, $N=P2^u$ angle slots and $w$ bits in the signed averages, [`compile`](../LinearQFT/Compiler/Compile.lean) bounds the additional diamond error by $(36N+2)/2^w$. If there are at most $g$ elementary operations and $k$ chunks per angle, we allow $16(kg+w)$ calls to injection and refill in total.

[`table_size`](../LinearQFT/Compiler/Budget.lean) takes $u$ to be half the bit length of $n$, rounded down. Then $N$ times the squared bit length is eventually at most $n$ whenever $P$ is logarithmic. [`linear`](../LinearQFT/Compiler/Linear.lean) derives a linear worst-case gate count at inverse-polynomial accuracy. [`compile_schedule`](../LinearQFT/Paper/CliffordT.lean) applies this bound to the exact scheduled channel used in Section V, with half the error budget for its approximation of the QFT and half for compilation. [`clifford_t_qft`](../LinearQFT/Paper/CliffordT.lean) quantifies over all positive-degree polynomials with nonnegative leading coefficient and all sufficiently large input widths.

### Computing the graph

Both programs use the [same bit machine](../LinearQFT/External/BitMachine.lean) as the classical cost theorem. [Composition and iteration](../LinearQFT/BitCode/Compose.lean) redirect transitions of a finite control. Each transition reads or writes a single bit, and [the simulation](../LinearQFT/BitCode/Machine.lean) preserves the step count.

For the graph of index $p$, put $a=96r$, where $r$ is fixed by the choice of seed. [The dimension program](../LinearQFT/BitCode/Dimensions.lean) writes the binary expansions of $2^{a+2p}$ and $2^{a+2p-2}$. It adds two low zeros to each answer per [decrement](../LinearQFT/BitCode/Decrement.lean) until the index reaches zero. The bound includes all tape accesses, even when $p=0$.

For a neighbor query, the [first ten port bits and the low $a$ column bits](../LinearQFT/BitCode/Read.lean) select a short walk and a local check. The walk acts on the two coordinates by [two affine forms](../LinearQFT/BitCode/Affine.lean). Each form $u x+v y+c$ needs only [a carry between zero and $u+v+c$](../LinearQFT/BitCode/Carry.lean), so the carries fit in the fixed control. The [machine](../LinearQFT/BitCode/PairStream.lean) reads and writes one pair of bits at a time. [The resulting integer](../LinearQFT/BitCode/Row.lean) is the address of the requested check, including the case of zero. [`asked`](../LinearQFT/BitCode/Explicit.lean) proves that this is precisely the requested entry in increasing order.

For $h$ columns, both machines halt within $64\,\mathrm{bits}(h+2)^2$ transitions. The time bound counts one transition per bit operation. The fixed table may be very large. Only its existence is needed to choose a single finite controller before the input width is known.

### Physical Clifford+T compilation

[`addressed_clifford_t_qft`](../LinearQFT/Paper/Hardware.lean) strengthens the compilation theorem to the [addressed instruction model](../LinearQFT/Assembly/Exec.lean). [The allowed instructions](../LinearQFT/Hardware/Alphabet.lean) are H, the rotation with numerator 1 and denominator 8, CNOT, reset and computational readout. [Generating a random word](../LinearQFT/Hardware/Sample.lean) takes exactly three instructions per bit. In particular, there are no external random bits in this version.

A measurement can change which qubits are live. [`places`](../LinearQFT/Hardware/Place.lean) tracks the available wires on each history and [`Paths.close`](../LinearQFT/Hardware/Close.lean) combines the resulting continuations into a single adaptive computation. [The final transfer](../LinearQFT/Hardware/Return.lean) uses two swaps per data qubit, via a fresh register. Each swap takes [three CNOTs](../LinearQFT/Hardware/Swap.lean) and we charge one reset and one readout for each transfer. [`addressed`](../LinearQFT/Hardware/Addressed.lean) therefore turns a budget of $g$ into $g+10n$ instructions using at most $g+2n$ auxiliary wires. The channel is unchanged, every answer stream selects a unique trace and the output is on the original data wires.
