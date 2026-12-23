# Hexagon v2 proof map

[Main theorem](HexagonV2/Main.lean) · [Paper](../paper/optimal-qft.pdf) · [Build instructions](README.md#reproducing-the-checks)

The proof compares each circuit with two independent minima. A circuit competes if its output on the data register satisfies the diamond-norm condition, even if it leaves information in its auxiliary registers. Our construction also bounds the joint error before discarding those registers.

## Results in the paper

| Part | Where to start |
| --- | --- |
| Theorem I.1, ordinary and controlled QFT | [Both layouts](HexagonV2/Construction.lean) · [Real logarithms](HexagonV2/Main.lean) · [Precision in bits](HexagonV2/Simultaneous/Dyadic.lean) |
| Section III, successive blocks | [Reusing workspace](HexagonV2/Frame/Serial.lean) · [Controlled lists](HexagonV2/Switch/List.lean) |
| Sections IV–V, overlapping words and phase correction | [Overlapping layer](HexagonV2/Arrange/Layer.lean) · [Correction](HexagonV2/Combinations/Correction.lean) · [All widths](HexagonV2/Frame/All.lean) |
| Appendix A.15, gate and depth lower bounds | [Gate count](HexagonV2/Gates/Minimum.lean) · [Depth](HexagonV2/Simultaneous/Minimum.lean) · [Both bounds on one list](HexagonV2/Simultaneous/Optimal.lean) |
| Appendix A.15, unrestricted local gates | [Embedding the finite gate set](HexagonV2/Continuous/Circuit.lean) · [Optimality](HexagonV2/Continuous/Optimal.lean) · [Free one-qubit layers](HexagonV2/Continuous/Free.lean) |
| Theorem I.2 and Appendix A.16 | [Expected adaptive T-count](HexagonV2/Gates/Adaptive.lean) · [Adaptive lower bound](../../measurement-free/lean/UnitaryQFT/TCount/) |

## Overlapping words and the ideal circuit

* [Coordinates](HexagonV2/Overlap/Coordinates.lean) proves that preparing the overlapping words and recombining the outputs are bijections on the entire computational basis.
* [Phase](HexagonV2/Overlap/Phase.lean) proves the exact correction identity for any number of words, including signed high digits and modular offsets.
* [Circuit](HexagonV2/Overlap/Circuit.lean) proves that, after the entrywise correction, the product of short transforms is the desired QFT tensored with the offset transforms.
* [Tail](HexagonV2/Overlap/Tail.lean) and [Erase](HexagonV2/Overlap/Erase.lean) bound the discarded frequency mass and show why the remaining factor is independent of the input.
* [Generator](HexagonV2/Correction/Generator.lean) and [Budget](HexagonV2/Correction/Budget.lean) express the missing phase through Boolean tests and bound the truncation error directly in operator norm.
* [Block](HexagonV2/Correction/Block.lean) and [Normalize](HexagonV2/Correction/Normalize.lean) compute the block of one pass and analyze the rounded acceptance probability and one amplification step.

**Accuracy of the ideal circuit.** [overlapping_accuracy](HexagonV2/Correction/Parameters.lean) constructs the matrices and proves joint error at most $2^{-P/4}/2$ and diamond error at most $2^{-P/4}$ for $P=2^\ell$ and $\ell\ge16$. The initial isometry, unitary, partial trace and target QFT are explicit. This step uses ideal short transforms and a normalized superposition of monomials.

## Short transforms

**Coherent list checks.** [Kick](HexagonV2/Checks/Kick.lean) and [Coherent](HexagonV2/Checks/Coherent.lean) prove that a shared subtraction preserves the Fourier label and produces independent probes. [Circuit](HexagonV2/Checks/Circuit.lean) constructs the unitary that records rejection and undoes the comparisons. [Behavior](HexagonV2/Checks/Behavior.lean) computes its exact zero block. For $K$ words, [implemented_checks](HexagonV2/Checks/Seeds.lean) bounds the operator error by $2^{-\lfloor \ell K/C\rfloor}$ when each word uses a verified $O(s+\ell)$-gate preparation, where $s$ is the word width and $\ell\ge C$. The encoding and its transpose use $O(K)$ word additions. The gate-level schedule is in [CheckCost](HexagonV2/CheckCost).

**Two checks and a product phase.** [First](HexagonV2/Twice/First.lean), [Average](HexagonV2/Twice/Average.lean) and [Second](HexagonV2/Twice/Second.lean) give the two-pass circuit and bound its zero-block error by three times the error of one label check. [Scalar](HexagonV2/Twice/Scalar.lean) proves that the coefficient is $\mu^{2K}$, where $\mu$ is computed on a single word. [batch_phases](HexagonV2/Twice/Family.lean) instantiates the construction, including rounding and amplification, to joint error $2^{-r}$ when $4K\le 2^\ell$ and $2r+8\le\lfloor\ell K/C\rfloor$. [PassCost](HexagonV2/PassCost) supplies a gate-level schedule for both passes.

**Short transforms with the stronger seed.** [Reader](HexagonV2/Erase/Reader.lean), [Twirl](HexagonV2/Erase/Twirl.lean) and [Replace](HexagonV2/Erase/Replace.lean) analyze [bitwise XOR erasure](HexagonV2/Erase/Clear.lean), averaging over shifts and both approximate product phases. For $K$ words of $s\le 2q$ bits, [short_transforms](HexagonV2/Erase/Family.lean) constructs the batch unitary and proves joint error at most $2^{-r}$ and diamond error at most $2^{1-r}$ whenever $1\le K\le 2^q$ and $r\le 8qK$. Each seed has $O(q)$ gates and the encoding and its transpose use $O(K)$ word additions.

**Overlapping circuit with approximate batches.** [Select](HexagonV2/Plug/Select.lean) factors the selected operations into input tests, one shared layer and output tests. [Pass](HexagonV2/Plug/Pass.lean) charges three batch errors. [batch_overlap](HexagonV2/Plug/Family.lean) composes the short transforms, correction and final amplification and proves joint error at most $2^{-P/4}/2$ and diamond error at most $2^{-P/4}$ for $P=2^\ell$, $\ell\ge16$. This calculation still uses an ideal preparation of the correction terms.

## Gate lists and depth

**Scheduling the word preparations.** [merge](HexagonV2/Schedule/Merge.lean) interleaves disjoint physical gate lists and preserves the exact matrix. [array](HexagonV2/Schedule/Array.lean) gives the tensor product at the maximum row depth. For the very same batches as above, [scheduled_seeds](HexagonV2/Schedule/Family.lean) proves that each parallel bank of word preparations or inverses has $O(P)$ gates and wires and $O(\log P)$ depth. This counts gates on the data and probe rows separately from the shared arithmetic.

**Arithmetic stages.** [staged_encoder](HexagonV2/Network/Family.lean) and [Certificate.both](HexagonV2/Network/Length.lean) give the encoder and its transpose at most $7\lceil\log_2 K\rceil+2$ bounded-degree stages on $K$ words, with $O(K)$ word slots overall. These are word operations. The degree bound comes from the same graph as the distance proof.

**Reversible logic.** [Builds.list](HexagonV2/Physical/List.lean) extracts a gate list with bounds on length, auxiliary qubits and depth. [Builds.rows](HexagonV2/Physical/Rows.lean) accounts for private workspace when running disjoint circuits in parallel. [Computes.clean](HexagonV2/Physical/Uncompute.lean) copies the answer once and reverses the entire calculation. [table_budget](HexagonV2/Physical/Tables.lean) proves a common constant depth for any number of independent truth tables of fixed arity.

**The encoder and its transpose.** [encoder_budget](HexagonV2/Arithmetic/Budget.lean) compiles both linear maps into reversible computations using $O(Kq)$ gates and work qubits in depth $O(q)$ for $K\le 2^q$ words of at most $2q$ bits. [Matching](HexagonV2/Arithmetic/Matching.lean) splits every fixed-degree layer into disjoint copies. [Carry](HexagonV2/Arithmetic/Carry.lean) keeps sums in two words until one final carry propagation. [Compile](HexagonV2/Arithmetic/Compile.lean) applies these bounds to the full recursive program.

**Testing all the labels coherently.** [coherent_budget](HexagonV2/CheckCost/Budget.lean) gives $O(Kq)$ gates and auxiliary qubits in depth $O(q)$ for the full check controlled by a quantum register of proposed labels. This includes the transposed encoding, controlled subtractions, inverse word preparations, comparisons, threshold and uncomputation. [threshold_cost](HexagonV2/Arithmetic/Threshold.lean) proves linear size and logarithmic depth for counting any number of flags.

**Amplitude amplification.** [transport](HexagonV2/Boost/Transport.lean) moves the reflection to the actual zero-initialized work register. [normalize](HexagonV2/Boost/Normalize.lean) compiles the entire amplification step, including the global sign and the comparison against the supplied rounding threshold. [ge_cost](HexagonV2/Arithmetic/CompareWord.lean) compares long words in linear size and logarithmic depth. Selecting the threshold in classical preprocessing is separate.

**Cost and accuracy together for product phases.** [product_phases](HexagonV2/PassCost/Family.lean) proves that for $1\le K\le 2^q$ pairs of $s\le 2q$ bit words and $r\le 8qK$ the same circuit uses $O(Kq)$ gates and auxiliary qubits in depth $O(q)$ and achieves joint error $2^{-r}$ and diamond error at most $2^{1-r}$. [Realized](HexagonV2/Physical/Device.lean) accounts for the work register of the logical circuit and the scratch space of its physical implementation. The word operations use the existing serial generator. This theorem concerns the quantum cost with the thresholds supplied.

**Short transforms with both amplification steps.** [printed_batches](HexagonV2/Words/List.lean) gives one finite list of Hadamard, $T$ and CNOT gates satisfying all four bounds. For $q\ge8$, $1\le s\le 2q$, $1\le K\le2^q$ and $r\le3qK$, it uses $O(Kq)$ gates and auxiliary qubits in depth $O(q)$ and achieves joint error $2^{-r}$ and diamond error at most $2^{1-r}$. [whole_list](HexagonV2/Words/Normalize.lean) needs only average success probability at least $1/2$ for the word reader. It includes the two uses of the product phase, XOR erasure, the rounded factor $\gamma$ on each word, the resulting factor $\gamma^K$ on the batch and the final amplification. [readers](HexagonV2/Words/Family.lean) uses the existing short-word generator at constant accuracy. [printed](HexagonV2/Physical/Printed.lean) proves that printing the list preserves the joint error.

## Assembling the circuit

**The overlapping layer.** [overlap_layer](HexagonV2/Arrange/Layer.lean) implements the uncorrected matrix $A$, including the two changes of variables, in $O(P)$ gates and auxiliary qubits and depth $O(q)$, where $P=q(g+1)$ in the Lean files. Here $g$ counts the paired words and there is one more unpaired word. [undo](HexagonV2/Arrange/Input.lean) uses a parallel prefix of two-state carry maps to recover the input and clear the old registers. [split_carry](HexagonV2/Arrange/Signed.lean) proves that the signed correction to the output is a difference of two shifted unsigned integers. [input_move and output_move](HexagonV2/Arrange/Endpoints.lean) include the costs of both permutations. The error in $A$ comes from the two batches of short transforms. This result precedes the correction of the missing phases.

**Reducing to the correction.** [Frame.one_block](HexagonV2/Frame/Family.lean) reduces the parallel upper bound to the explicit hypothesis `Restores`. This is a gate implementation of the small phase correction from the restricted overlapping layer to the corrected zero block. [restricted_layer](HexagonV2/Frame/Compress.lean) implements the input and frequency masks. [recover](HexagonV2/Frame/Recover.lean) includes the inverse offset transforms, removal of the window and amplification. [all_widths](HexagonV2/Frame/All.lean) and [successive](HexagonV2/Frame/Serial.lean) show how a single-block bound yields the all-input construction and the successive-block lists. The proof discharges the remaining hypothesis in [Ports.restores](HexagonV2/Combinations/Correction.lean).

**Controlling the parallel circuit.** [Switch.control](HexagonV2/Switch/Joint.lean) preserves the joint error of any scheduled approximation. It charges for distributing and uncomputing the control, including controls on work qubits. [Switch.both](HexagonV2/Switch/List.lean) derives the ordinary and controlled schedules and the successive-block construction from `Restores`.

## Correcting the omitted phases

**Implementing the correction.** [Mean.single_call](HexagonV2/Mean/Terms.lean) proves that a common register for the two diagonal tests suffices. It uses the approximate Fourier layer once and adds its error only once. [Mean.operator_error](HexagonV2/Mean/Error.lean) converts a scalar error on accepted entries into an operator error. [Mean.sufficient](HexagonV2/Mean/Reduction.lean) implements the constant term with three qubits and reduces `Restores` to preparing the nonconstant terms within the stated cost.

**Sampling terms.** [Marks.tree](HexagonV2/Marks/Tree.lean) generates a sparse subset in linear size and logarithmic depth. [Marks.partition](HexagonV2/Marks/Probability.lean) gives each accepted description its probability from the number of specified bits. [Arithmetic.total_cost](HexagonV2/Arithmetic/Total.lean) sums short words without propagating carries at every level.

**Factorial weights.** [Factorial.manuscript](HexagonV2/Factorial/Trial.lean) proves the strict-order probability and geometric correction in the manuscript. [Factorial.error](HexagonV2/Factorial/Cut.lean) bounds the joint truncation error for the implementation with wider random keys. [Factorial.local_cost](HexagonV2/Factorial/Cost.lean) counts the gates and depth of the comparisons within each row.

**From draws to coefficients.** [Lookup.sorting](HexagonV2/Lookup/Sort.lean) checks a sorting network by verifying its layers in parallel. [Factorial.checker](HexagonV2/Factorial/Checker.lean) also checks comparisons that cross row boundaries. [Degrees.sampler](HexagonV2/Degrees/Sampler.lean) samples the two list lengths. [Expansion.contribution_avg](HexagonV2/Expansion/Weight.lean) computes the exact mean for fixed lengths and a valid route. [Expansion.approximates](HexagonV2/Expansion/Series.lean) proves the aggregate scalar error bound including the two cutoffs.

**Routing and bit queries.** [Transport.family](HexagonV2/Transport/Family.lean) replicates a group once per row it needs. [Lookup.batch_reading](HexagonV2/Lookup/Batch.lean) verifies the local and remote addresses together. [Ports.reads_table](HexagonV2/Ports/Read.lean) identifies the bit each query reads after routing, and [Ports.table_price](HexagonV2/Ports/Remote.lean) bounds the number of specified bits. [Ports.available](HexagonV2/Parameters/Available.lean) proves that the required capacities fit simultaneously.

**Correction coefficients.** [Atoms.family](HexagonV2/Atoms/Family.lean) expresses the omitted phase as an exponential of bit products. [Pay.error](HexagonV2/Pay/Test.lean) bounds the error in the probability assigned to a coefficient. [Pay.approve_cost](HexagonV2/Pay/Cost.lean) counts the gates and depth of this comparison.

**Closing the proof.** [Setup.represents](HexagonV2/Combinations/Representation.lean) bounds the error of the weighted sum for each allowed matrix entry. [Ports.size](HexagonV2/Combinations/Size.lean) bounds the gate count and depth of the same two diagonal tests. [Ports.correction](HexagonV2/Combinations/Correction.lean) chooses the common parameters, so [constructions](HexagonV2/Construction.lean) requires no implementation hypothesis. [optimal_resources](HexagonV2/Main.lean) compares each resulting list with both minima on the real logarithmic scales.

## Classical generation and output

[Uniform.optimal](HexagonV2/Uniform/Bridge.lean) proves both optima for the actual lists returned by [two executable generators](HexagonV2/Uniform/Generator.lean). [Uniform.verified](HexagonV2/Uniform/Serial.lean) covers the alternative with reusable workspace as well. The inputs are the number of qubits $n$ and the precision $m=\lceil\log_2(1/\varepsilon)\rceil$ in bits. The programs use exhaustive search. The time bound for the outer scan of successive blocks begins after the short list is available.

For $N=n+m$, [Uniform.output](HexagonV2/Uniform/Output.lean) proves that writing all four lists from binary gate records costs $O(N\log N)$ bit operations. [Printing.roundtrip](HexagonV2/Printing/Packet.lean) recovers the wire count and every gate. [Printing.competing](HexagonV2/Printing/Sharp.lean) gives a matching lower bound on the number of bits for any polylogarithmic-depth competitor in this fixed-width format. Each [layer](HexagonV2/Printing/Capacity.lean) has at most one gate per wire, so a circuit with $\Omega(N)$ gates must still use addresses of length $\Omega(\log N)$.

**Calibration.** [Accuracy](HexagonV2/Calibration/Accuracy.lean) covers the common scalar factors in the two checks, word reader, amplification and offset window. [Bisection](HexagonV2/Calibration/Bisection.lean) computes cutoffs, and [Ratios](HexagonV2/Calibration/Ratios.lean) controls the arithmetic with dyadic inputs.

**Short-word generation.** [WordSeeds.word_tests](HexagonV2/WordSeeds/Family.lean) verifies a generated circuit at width $s$ and precision $\ell$. [Assembly](HexagonV2/WordSeeds/Assembly.lean) bounds the candidate count and [Charges](HexagonV2/WordSeeds/Charges.lean) bounds the specified costs by $2^{O(s+\ell)}$. When $s+\ell$ is logarithmic in the overall problem size, this bounds those costs by a polynomial.

The complete preprocessing argument, including Appendix A.11–A.14, still relies on the written proof.
