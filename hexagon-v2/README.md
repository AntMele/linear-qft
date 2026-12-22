# Optimal Approximate Quantum Fourier Transform

The Lean 4 proof of the simultaneous gate and depth bounds starts in [Main.lean](lean/HexagonV2/Main.lean). For the ordinary and controlled QFT, the proof gives a **single gate list per target** with both upper bounds. It also proves lower bounds for every competing circuit, with no restriction on the number of auxiliary qubits.

Write $m=\lceil\log_2(1/\varepsilon)\rceil$ and $N=n+m$. Both constructions work for $n\ge1$. The optimality statements assume $n\ge4$ and $0<\varepsilon<1$.

| Result | Lean entry point |
| --- | --- |
| The same list has $\Theta(N)$ gates, $\Theta(\log N)$ depth and $O(N)$ auxiliary qubits. | [optimal_qft and optimal_resources](lean/HexagonV2/Main.lean) |
| The alternative uses $O(N)$ gates, $O(N)$ depth and $O(m+\log(2n))$ auxiliary qubits. | [constructions](lean/HexagonV2/Construction.lean) |
| At $\varepsilon=2^{-n}$ the parallel list has linear size and logarithmic depth. | [dyadic_resources](lean/HexagonV2/Main.lean) and [DyadicBounds.exponential](lean/HexagonV2/Simultaneous/Dyadic.lean) |
| With arbitrary two-qubit gates and free one-qubit gates, the lower bounds are $\Omega(n)$ two-qubit gates and $\Omega(\log n)$ depth. | [continuous_lower](lean/HexagonV2/Depth/Continuous.lean) |
| The optimal expected adaptive $T$ count is $\Theta(N)$, with the lower bound even on average over uniformly random basis inputs. | [expected_T](lean/HexagonV2/Gates/Adaptive.lean) |

The gate set for the first three rows is Hadamard, $T$ and CNOT. Gates in each [layer](lean/HexagonV2/Gates/Layers.lean) act on disjoint wires. Every list meets the joint operator-norm bound $\varepsilon/2$ and the diamond-norm bound $\varepsilon$ after discarding its workspace. The [gate](lean/HexagonV2/Gates/Minimum.lean) and [depth](lean/HexagonV2/Simultaneous/Minimum.lean) minima impose only the diamond-norm bound.

## How the proof fits together

1. [Short transforms](lean/HexagonV2/Words/List.lean) use two stages of amplification. [Overlapping words](lean/HexagonV2/Arrange/Layer.lean) reduce the full transform to two batches and a missing phase.
2. [The diagonal tests](lean/HexagonV2/Combinations/Representation.lean) produce that correction. [Their gate and depth bounds](lean/HexagonV2/Combinations/Size.lean) cover routing, comparisons, table reads and uncomputation.
3. [The correction theorem](lean/HexagonV2/Combinations/Correction.lean) closes the implementation hypothesis. [The two constructions](lean/HexagonV2/Construction.lean) then give both layouts, including controls.
4. [Simultaneous optimality](lean/HexagonV2/Simultaneous/Optimal.lean) compares one numbered list and its own schedule with both minima.

The formal implementation uses the [existing word generator](lean/HexagonV2/Checks/Seeds.lean) for individual short preparations and [wider random keys](lean/HexagonV2/Factorial/Cut.lean) for the factorial weights. The gate and depth theorems do not assume any unproved circuit-cost bound. The deterministic quasilinear **classical generation time** in the manuscript is a separate claim and is not certified by these theorems.

## Reproduce the checks

Clone the entire repository. The Lake project imports the sibling packages in `adaptive` and `measurement-free/lean`. The [toolchain](lean/lean-toolchain) and [manifest](lean/lake-manifest.json) pin Lean and its dependencies.

```sh
cd hexagon-v2/lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

[Audit.lean](lean/scripts/Audit.lean) checks the imported project declarations, including private helpers. It fails on any axiom outside `propext`, `Quot.sound` and `Classical.choice`, and reports the dependencies of the named results.

<details>
<summary>Detailed guide to the intermediate results</summary>

## Proof guide

* [Coordinates](lean/HexagonV2/Overlap/Coordinates.lean) proves that preparing the overlapping words and recombining the outputs are bijections on the entire computational basis.
* [Phase](lean/HexagonV2/Overlap/Phase.lean) proves the exact correction identity for any number of words, including signed high digits and modular offsets.
* [Circuit](lean/HexagonV2/Overlap/Circuit.lean) proves that, after the entrywise correction, the product of short transforms is the desired QFT tensored with the offset transforms.
* [Tail](lean/HexagonV2/Overlap/Tail.lean) and [Erase](lean/HexagonV2/Overlap/Erase.lean) bound the discarded frequency mass and show why the remaining factor is independent of the input.
* [Generator](lean/HexagonV2/Correction/Generator.lean) and [Budget](lean/HexagonV2/Correction/Budget.lean) express the missing phase through Boolean tests and bound the truncation error directly in operator norm.
* [Block](lean/HexagonV2/Correction/Block.lean) and [Normalize](lean/HexagonV2/Correction/Normalize.lean) compute the block of one pass and analyze the rounded acceptance probability and one amplification step.

**Accuracy of the ideal circuit.** [overlapping_accuracy](lean/HexagonV2/Correction/Parameters.lean) constructs the matrices and proves joint error at most $2^{-P/4}/2$ and diamond error at most $2^{-P/4}$ for $P=2^\ell$ and $\ell\ge16$. The initial isometry, unitary, partial trace and target QFT are explicit. This step uses ideal short transforms and a normalized superposition of monomials.

**Coherent list checks.** [Kick](lean/HexagonV2/Checks/Kick.lean) and [Coherent](lean/HexagonV2/Checks/Coherent.lean) prove that a shared subtraction preserves the Fourier label and produces independent probes. [Circuit](lean/HexagonV2/Checks/Circuit.lean) constructs the unitary that records rejection and undoes the comparisons. [Behavior](lean/HexagonV2/Checks/Behavior.lean) computes its exact zero block. For $K$ words, [implemented_checks](lean/HexagonV2/Checks/Seeds.lean) bounds the operator error by $2^{-\lfloor \ell K/C\rfloor}$ when each word uses a verified $O(s+\ell)$-gate preparation, where $s$ is the word width and $\ell\ge C$. The encoding and its transpose use $O(K)$ word additions. The gate-level schedule is in [CheckCost](lean/HexagonV2/CheckCost).

**Two checks and a product phase.** [First](lean/HexagonV2/Twice/First.lean), [Average](lean/HexagonV2/Twice/Average.lean) and [Second](lean/HexagonV2/Twice/Second.lean) give the two-pass circuit and bound its zero-block error by three times the error of one label check. [Scalar](lean/HexagonV2/Twice/Scalar.lean) proves that the coefficient is $\mu^{2K}$, where $\mu$ is computed on a single word. [batch_phases](lean/HexagonV2/Twice/Family.lean) instantiates the construction, including rounding and amplification, to joint error $2^{-r}$ when $4K\le 2^\ell$ and $2r+8\le\lfloor\ell K/C\rfloor$. [PassCost](lean/HexagonV2/PassCost) supplies a gate-level schedule for both passes.

**Short transforms with the stronger seed.** [Reader](lean/HexagonV2/Erase/Reader.lean), [Twirl](lean/HexagonV2/Erase/Twirl.lean) and [Replace](lean/HexagonV2/Erase/Replace.lean) analyze [bitwise XOR erasure](lean/HexagonV2/Erase/Clear.lean), averaging over shifts and both approximate product phases. For $K$ words of $s\le 2q$ bits, [short_transforms](lean/HexagonV2/Erase/Family.lean) constructs the batch unitary and proves joint error at most $2^{-r}$ and diamond error at most $2^{1-r}$ whenever $1\le K\le 2^q$ and $r\le 8qK$. Each seed has $O(q)$ gates and the encoding and its transpose use $O(K)$ word additions.

**Overlapping circuit with approximate batches.** [Select](lean/HexagonV2/Plug/Select.lean) factors the selected operations into input tests, one shared layer and output tests. [Pass](lean/HexagonV2/Plug/Pass.lean) charges three batch errors. [batch_overlap](lean/HexagonV2/Plug/Family.lean) composes the short transforms, correction and final amplification and proves joint error at most $2^{-P/4}/2$ and diamond error at most $2^{-P/4}$ for $P=2^\ell$, $\ell\ge16$. This calculation still uses an ideal preparation of the correction terms.

**Scheduling the word preparations.** [merge](lean/HexagonV2/Schedule/Merge.lean) interleaves disjoint physical gate lists and preserves the exact matrix. [array](lean/HexagonV2/Schedule/Array.lean) gives the tensor product at the maximum row depth. For the very same batches as above, [scheduled_seeds](lean/HexagonV2/Schedule/Family.lean) proves that each parallel bank of word preparations or inverses has $O(P)$ gates and wires and $O(\log P)$ depth. This counts gates on the data and probe rows separately from the shared arithmetic.

**Arithmetic stages.** [staged_encoder](lean/HexagonV2/Network/Family.lean) and [Certificate.both](lean/HexagonV2/Network/Length.lean) give the encoder and its transpose at most $7\lceil\log_2 K\rceil+2$ bounded-degree stages on $K$ words, with $O(K)$ word slots overall. These are word operations. The degree bound comes from the same graph as the distance proof.

**Reversible logic.** [Builds.list](lean/HexagonV2/Physical/List.lean) extracts a gate list with bounds on length, auxiliary qubits and depth. [Builds.rows](lean/HexagonV2/Physical/Rows.lean) accounts for private workspace when running disjoint circuits in parallel. [Computes.clean](lean/HexagonV2/Physical/Uncompute.lean) copies the answer once and reverses the entire calculation. [table_budget](lean/HexagonV2/Physical/Tables.lean) proves a common constant depth for any number of independent truth tables of fixed arity.

**The encoder and its transpose.** [encoder_budget](lean/HexagonV2/Arithmetic/Budget.lean) compiles both linear maps into reversible computations using $O(Kq)$ gates and work qubits in depth $O(q)$ for $K\le 2^q$ words of at most $2q$ bits. [Matching](lean/HexagonV2/Arithmetic/Matching.lean) splits every fixed-degree layer into disjoint copies. [Carry](lean/HexagonV2/Arithmetic/Carry.lean) keeps sums in two words until one final carry propagation. [Compile](lean/HexagonV2/Arithmetic/Compile.lean) applies these bounds to the full recursive program.

**Testing all the labels coherently.** [coherent_budget](lean/HexagonV2/CheckCost/Budget.lean) gives $O(Kq)$ gates and auxiliary qubits in depth $O(q)$ for the full check controlled by a quantum register of proposed labels. This includes the transposed encoding, controlled subtractions, inverse word preparations, comparisons, threshold and uncomputation. [threshold_cost](lean/HexagonV2/Arithmetic/Threshold.lean) proves linear size and logarithmic depth for counting any number of flags.

**Amplitude amplification.** [transport](lean/HexagonV2/Boost/Transport.lean) moves the reflection to the actual zero-initialized work register. [normalize](lean/HexagonV2/Boost/Normalize.lean) compiles the entire amplification step, including the global sign and the comparison against the supplied rounding threshold. [ge_cost](lean/HexagonV2/Arithmetic/CompareWord.lean) compares long words in linear size and logarithmic depth. Selecting the threshold in classical preprocessing is separate.

**Cost and accuracy together for product phases.** [product_phases](lean/HexagonV2/PassCost/Family.lean) proves that for $1\le K\le 2^q$ pairs of $s\le 2q$ bit words and $r\le 8qK$ the same circuit uses $O(Kq)$ gates and auxiliary qubits in depth $O(q)$ and achieves joint error $2^{-r}$ and diamond error at most $2^{1-r}$. [Realized](lean/HexagonV2/Physical/Device.lean) accounts for the work register of the logical circuit and the scratch space of its physical implementation. The word operations use the existing serial generator. This theorem concerns the quantum cost with the thresholds supplied.

**Short transforms with both amplification steps.** [printed_batches](lean/HexagonV2/Words/List.lean) gives one finite list of Hadamard, $T$ and CNOT gates satisfying all four bounds. For $q\ge8$, $1\le s\le 2q$, $1\le K\le2^q$ and $r\le3qK$, it uses $O(Kq)$ gates and auxiliary qubits in depth $O(q)$ and achieves joint error $2^{-r}$ and diamond error at most $2^{1-r}$. [whole_list](lean/HexagonV2/Words/Normalize.lean) needs only average success probability at least $1/2$ for the word reader. It includes the two uses of the product phase, XOR erasure, the rounded factor $\gamma$ on each word, the resulting factor $\gamma^K$ on the batch and the final amplification. [readers](lean/HexagonV2/Words/Family.lean) uses the existing short-word generator at constant accuracy. [printed](lean/HexagonV2/Physical/Printed.lean) proves that printing the list preserves the joint error.

**The overlapping layer.** [overlap_layer](lean/HexagonV2/Arrange/Layer.lean) implements the uncorrected matrix $A$, including the two changes of variables, in $O(P)$ gates and auxiliary qubits and depth $O(q)$, where $P=q(g+1)$ in the Lean files. Here $g$ counts the paired words and there is one more unpaired word. [undo](lean/HexagonV2/Arrange/Input.lean) uses a parallel prefix of two-state carry maps to recover the input and clear the old registers. [split_carry](lean/HexagonV2/Arrange/Signed.lean) proves that the signed correction to the output is a difference of two shifted unsigned integers. [input_move and output_move](lean/HexagonV2/Arrange/Endpoints.lean) include the costs of both permutations. The error in $A$ comes from the two batches of short transforms. This result precedes the correction of the missing phases.

**Reducing to the correction.** [Frame.one_block](lean/HexagonV2/Frame/Family.lean) reduces the parallel upper bound to the explicit hypothesis `Restores`. This is a gate implementation of the small phase correction from the restricted overlapping layer to the corrected zero block. [restricted_layer](lean/HexagonV2/Frame/Compress.lean) implements the input and frequency masks. [recover](lean/HexagonV2/Frame/Recover.lean) includes the inverse offset transforms, removal of the window and amplification. [all_widths](lean/HexagonV2/Frame/All.lean) and [successive](lean/HexagonV2/Frame/Serial.lean) show how a single-block bound yields the all-input construction and the successive-block lists. The proof discharges the remaining hypothesis in [Ports.restores](lean/HexagonV2/Combinations/Correction.lean).

**Controlling the parallel circuit.** [Switch.control](lean/HexagonV2/Switch/Joint.lean) preserves the joint error of any scheduled approximation. It charges for distributing and uncomputing the control, including controls on work qubits. [Switch.both](lean/HexagonV2/Switch/List.lean) derives the ordinary and controlled schedules and the successive-block construction from `Restores`.

**Implementing the correction.** [Mean.single_call](lean/HexagonV2/Mean/Terms.lean) proves that a common register for the two diagonal tests suffices. It uses the approximate Fourier layer once and adds its error only once. [Mean.operator_error](lean/HexagonV2/Mean/Error.lean) converts a scalar error on accepted entries into an operator error. [Mean.sufficient](lean/HexagonV2/Mean/Reduction.lean) implements the constant term with three qubits and reduces `Restores` to preparing the nonconstant terms within the stated cost.

**Sampling terms.** [Marks.tree](lean/HexagonV2/Marks/Tree.lean) generates a sparse subset in linear size and logarithmic depth. [Marks.partition](lean/HexagonV2/Marks/Probability.lean) gives each accepted description its probability from the number of specified bits. [Arithmetic.total_cost](lean/HexagonV2/Arithmetic/Total.lean) sums short words without propagating carries at every level.

**Factorial weights.** [Factorial.manuscript](lean/HexagonV2/Factorial/Trial.lean) proves the strict-order probability and geometric correction in the manuscript. [Factorial.error](lean/HexagonV2/Factorial/Cut.lean) bounds the joint truncation error for the implementation with wider random keys. [Factorial.local_cost](lean/HexagonV2/Factorial/Cost.lean) counts the gates and depth of the comparisons within each row.

**From draws to coefficients.** [Lookup.sorting](lean/HexagonV2/Lookup/Sort.lean) checks a sorting network by verifying its layers in parallel. [Factorial.checker](lean/HexagonV2/Factorial/Checker.lean) also checks comparisons that cross row boundaries. [Degrees.sampler](lean/HexagonV2/Degrees/Sampler.lean) samples the two list lengths. [Expansion.contribution_avg](lean/HexagonV2/Expansion/Weight.lean) computes the exact mean for fixed lengths and a valid route. [Expansion.approximates](lean/HexagonV2/Expansion/Series.lean) proves the aggregate scalar error bound including the two cutoffs.

**Routing and bit queries.** [Transport.family](lean/HexagonV2/Transport/Family.lean) replicates a group once per row it needs. [Lookup.batch_reading](lean/HexagonV2/Lookup/Batch.lean) verifies the local and remote addresses together. [Ports.reads_table](lean/HexagonV2/Ports/Read.lean) identifies the bit each query reads after routing, and [Ports.table_price](lean/HexagonV2/Ports/Remote.lean) bounds the number of specified bits. [Ports.available](lean/HexagonV2/Parameters/Available.lean) proves that the required capacities fit simultaneously.

**Correction coefficients.** [Atoms.family](lean/HexagonV2/Atoms/Family.lean) expresses the omitted phase as an exponential of bit products. [Pay.error](lean/HexagonV2/Pay/Test.lean) bounds the error in the probability assigned to a coefficient. [Pay.approve_cost](lean/HexagonV2/Pay/Cost.lean) counts the gates and depth of this comparison.

**Closing the proof.** [Setup.represents](lean/HexagonV2/Combinations/Representation.lean) bounds the error of the weighted sum for each allowed matrix entry. [Ports.size](lean/HexagonV2/Combinations/Size.lean) bounds the gate count and depth of the same two diagonal tests. [Ports.correction](lean/HexagonV2/Combinations/Correction.lean) chooses the common parameters, so [constructions](lean/HexagonV2/Construction.lean) requires no implementation hypothesis. [optimal_resources](lean/HexagonV2/Main.lean) compares each resulting list with both minima on the real logarithmic scales.

</details>
