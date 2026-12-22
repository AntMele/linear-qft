# Unitary QFT · Lean 4 proofs

[Hexagon 2612.05861](https://hexagonmath.org/2612.05861) · [PDF](../paper/measurement-free-qft.pdf) · [LaTeX source](../paper/main.tex) · [Proof map](ProofMap.md) · [Source folders](#source-folders) · [Build instructions](#reproducing-the-checks)

**Lean proves the optimal gate count for the QFT and the controlled QFT.** For $n\ge4$ and $0<\varepsilon<1$, [`optimal_precision`](UnitaryQFT/Precision/LowerBound.lean#L100) gives matching upper and lower bounds of order $n+\log(1/\varepsilon)$. At diamond error $2^{-n}$, [`optimal_exponential`](UnitaryQFT/Paper/Linear.lean) gives a single constant $C$ such that at most $Cn$ gates and $Cn$ auxiliary qubits suffice for all $n\ge1$. Each transform requires at least $n$ gates over the stated alphabet. [`optimal_rate`](UnitaryQFT/Paper/Linear.lean) extends this to $2^{-cn}$ for any fixed $c>0$. The proofs use only Lean’s standard axioms.

## What Lean proves

* **Arbitrary accuracy.** Let $m=\lceil\log_2(1/\varepsilon)\rceil$ and $b=m+\lceil\log_2(2n)\rceil$. For every $n\ge1$ and $0<\varepsilon<1$, [`linear_gate_bound`](UnitaryQFT/Paper/Linear.lean) gives measurement-free circuits over Hadamard, $T$ and CNOT with $O(n+m)$ gates and $O(b)$ auxiliary qubits. For each transform, the [same circuit](UnitaryQFT/Paper/Statement.lean) has joint operator error at most $\varepsilon/2$ and diamond error at most $\varepsilon$ after the auxiliary qubits are discarded.
* **Lower bounds.** Any such circuit with diamond error below one uses at least $n$ gates for the [QFT](UnitaryQFT/Bounds/Lower.lean) or the [controlled QFT](UnitaryQFT/Bounds/ControlledLower.lean). For $n\ge4$, [Appendix N](UnitaryQFT/Precision/LowerBound.lean#L47-L70) gives $g\ge n+\log_2(1/\varepsilon)-5$ even if arbitrarily many auxiliary qubits initialized to zero are discarded. Joint operator error at most $\varepsilon/2$ gives $g\ge n+2\log_2(1/\varepsilon)-4$.
* **Small widths.** [Exact circuits](UnitaryQFT/Precision/Threshold.lean) exist for both transforms if and only if $n\le3$.
* **Adaptive $T$-count.** For $n\ge4$ and $0<\varepsilon<1$, [Theorem I.2](UnitaryQFT/TCount/Optimal.lean#L48) proves a matching $\Theta(n+\log(1/\varepsilon))$ bound on the expected $T$-count. The lower bound holds for the uniform distribution on basis inputs. The [proof](UnitaryQFT/TCount/) includes unbounded stopping times and a [four-qubit test](UnitaryQFT/TCount/Finite.lean) for the finite sizes.
* **Ideal construction.** [`Dyadic.ideal_arbitrary`](UnitaryQFT/Paper/Accuracy.lean) proves the diamond-norm guarantee for the ideal channel at arbitrary input widths. It uses ideal word operations, state preparations and the exact comparison overlap.
* **Binary decoding.** For sufficiently large $k$, [`Voting.physical_linear`](UnitaryQFT/Synthesis/LinearReadout.lean) gives a systematic encoder of length at most $4k$. Both encoding and decoding use $O(k)$ gates. With independent flip probabilities at most $2^{-48}$, the probability that decoding fails for any message is at most $k^{-5}$.
* **Coherent erasure.** [`Readout.linear_physical`](UnitaryQFT/Synthesis/LinearReadout.lean) erases the labels of $k$ Fourier states of $q$ qubits each with joint error at most $1/12$ on the labeled subspace. At the dyadic sizes used in the proof, it takes $O(kq)$ gates.
* **Cyclic checks.** [`Fixed.fixed_rate`](UnitaryQFT/Product/FixedChecks.lean) gives checks for pairs of Fourier labels whose combined weight is at most a fixed fraction of the array size. Both checks have linear arithmetic cost. The proof uses [bipartite Ramanujan graphs](UnitaryQFT/Frontier/).
* **The construction in Lemma III.2.** [The short circuit](UnitaryQFT/Sandwich/Generate.lean) uses $O(P)$ gates and auxiliary qubits and has joint operator error $2^{-\Omega(P)}$ on $P$ qubits. [The full generator](UnitaryQFT/Sandwich/Algorithm.lean) uses this circuit to produce both gate lists. Lean verifies the gate count, auxiliary qubits, joint and diamond errors and binary encodings.
* **An independent construction.** [The exhaustive search](UnitaryQFT/Classical/Generate.lean) takes only $n$ and $m$. It tries increasing gate and workspace budgets until both lists pass an exact test. [`Generate.uniform`](UnitaryQFT/Classical/Uniform.lean) proves termination with $O(n+m)$ gates and $O(b)$ auxiliary qubits and verifies both error bounds for the returned circuits.
* **Classical costs.** Given the lists, [`Generate.serialize`](UnitaryQFT/Classical/Uniform.lean) bounds the number of bit transitions needed to write them by $O(n\log(2n)+m\log(2m))$ for $m\ge1$. For [the correction on two short intervals](UnitaryQFT/Printer/PrintRouting.lean), Lean also bounds the cost of copying requests and collecting replies given the prepared constants. The [proof map](ProofMap.md#4-classical-preprocessing) also covers the short-register tables, the cyclic checks and the translation of wire indices.

## How the linear bound follows

[The final proof](UnitaryQFT/Paper/Linear.lean) combines two estimates. Both are proved in Lean.

1. For the mask in Appendix G, [`Fixed.transcript`](UnitaryQFT/Product/BandMask.lean) proves the circuit cost, uniform error and both Fourier tail bounds for the same construction.
2. For the Taylor correction in Appendix K, [`Fixed.linear_selection`](UnitaryQFT/Product/DigitLinear.lean) samples the terms with [probability error at most $2^{-29s}$ per term](UnitaryQFT/Product/DigitTrial.lean). The [batched lookups](UnitaryQFT/Product/LabelLinear.lean) allow repeated addresses and use $O(s)$ gates in total.

Together these estimates give a [linear circuit for the product phase](UnitaryQFT/Product/FixedUpper.lean) and hence [both Fourier transforms](UnitaryQFT/Synthesis/LinearReadout.lean). The constants can be very large.

## What remains open

**Lean verifies the gate lists and the error bounds for both circuits.** The remaining step is to bound the classical time to generate the short gate list in Lemma III.2. This would complete the proof of deterministic quasilinear generation time in Theorem I.1. The separate [exhaustive search](UnitaryQFT/Classical/SearchSize.lean) exceeds that budget.

1. **Generate the short lists and tables.** For a sufficiently large short transform of width $P=2^p$, the [seed generator](UnitaryQFT/SeedMaker/Tables.lean) takes $p$ and fixed parameters. It produces both gate lists and all three [inverse-power tables](UnitaryQFT/Recenter/Generate.lean). Lean bounds the charged search, simulation and arithmetic by $O(P(1+\log P)^{18})$.
2. **Assemble the short transform.** [The assembled circuit](UnitaryQFT/Sandwich/Assemble.lean) has a zero block approximating $(7/8)(63/64)^3 F_{2^P}$. Lean verifies [the operator error](UnitaryQFT/Sandwich/Dimension.lean) and [the resource bounds after compilation](UnitaryQFT/Sandwich/Emit.lean). Given its linear-size gate list, [final calibration](UnitaryQFT/Amplifier/Generate.lean) produces the short transform with $O(P\log(2P))$ additional bit operations.
3. **Write the full circuits.** Given the short transform, [the outer construction](UnitaryQFT/Listing/Uniform.lean) emits gate lists for the QFT and the controlled QFT. Lean bounds the work for the overlapping calls, control and serialization by $O(n\log(2n)+m\log(2m))$.

For step 2, the [gate printer](UnitaryQFT/Printer/Machine.lean) counts arithmetic on wire indices and visits to the gate list. Lean verifies the cost of [routing records](UnitaryQFT/Printer/Compaction.lean) and [printing the table queries](UnitaryQFT/Printer/Lookups.lean), including the [sorting passes](UnitaryQFT/Printer/SortRecords.lean). The [batch calculation](UnitaryQFT/Printer/AllLayers.lean) covers generation of the product and Fourier layers from [the seed tables](UnitaryQFT/Printer/PreparedBank.lean) and two graph readers, including the [row sampler](UnitaryQFT/Printer/PrintPivots.lean), [sign computation](UnitaryQFT/Printer/FieldSign.lean) and [three products](UnitaryQFT/Printer/PrintRefinement.lean). For [the correction on two short intervals](UnitaryQFT/Printer/PrintRouting.lean), Lean also bounds the cost of copying requests and collecting replies given the prepared constants. The [proof map](ProofMap.md#4-classical-preprocessing) describes the cost model.

The assembly in step 2 uses the following circuits.

* **Products and transforms.** [The inverse circuit](UnitaryQFT/Slot/Build.lean) reads the tables coherently. [The subword product generator](UnitaryQFT/Correction/Generate.lean) cancels the mean factor in Appendix D. [The subword Fourier generator](UnitaryQFT/Layer/Generate.lean) uses it and the forward table to obtain all short transforms in one batch. [The small phase circuit](UnitaryQFT/Routing/Generate.lean) corrects pairs of short fractions. [Full product phases](UnitaryQFT/Wide/Generate.lean) and [full word transforms](UnitaryQFT/Words/Generate.lean) have linear size and exponentially small error.
* **Phase comparison.** [The two-layer circuit](UnitaryQFT/Banks/Generate.lean) implements the comparison block and [the shift circuit](UnitaryQFT/Retain/Generate.lean) implements the retained phases. [The sampling rule](UnitaryQFT/Crossing/Normalize.lean) corrects the comparison overlap up to exponentially small error. [The overlap circuit](UnitaryQFT/Tiles/Finish.lean) implements it with a linear number of gates.
* **Taylor coefficients.** [The count circuit](UnitaryQFT/Multiplicity/Generate.lean) samples the group sizes and checks the multiplicities. Lean verifies a quasilinear construction of [the shared table](UnitaryQFT/PiTable/Time.lean) of $\pi/4$ and a [circuit for the reciprocal factorials](UnitaryQFT/Quotients/Generate.lean).
* **Omitted phases.** [The ordering proof](UnitaryQFT/Aligned/Plan.lean) matches the replicated input and output windows. [The decomposition](UnitaryQFT/BitPairs/Family.lean) accounts for every omitted phase. Lean bounds [the error in the grouped series](UnitaryQFT/Grouped/Error.lean) and verifies [the tests on each window](UnitaryQFT/Probes/Test.lean). [Local windows](UnitaryQFT/Panels/Generate.lean) and [distant pairs](UnitaryQFT/Distant/Generate.lean) have separate generators with a [verified cutoff bound](UnitaryQFT/Distant/Cut.lean). [Averaging the two tests with the sampled coefficients](UnitaryQFT/Payment/Ratio.lean) recovers the required scalar up to exponentially small error. [The input and output circuits](UnitaryQFT/Sandwich/Run.lean) apply the correction with one call to the retained circuit.

## Source folders

| What to look for | Where to start |
| --- | --- |
| Optimal gate count and the three-qubit threshold | [Precision](UnitaryQFT/Precision/) |
| Error criteria and resource bounds | [Paper](UnitaryQFT/Paper/) · [Bounds](UnitaryQFT/Bounds/) |
| Expected $T$-count with adaptive measurements | [TCount](UnitaryQFT/TCount/) · [Optimal.lean](UnitaryQFT/TCount/Optimal.lean#L48) |
| Reduction to short transforms, control and routing | [Reduction.lean](UnitaryQFT/Reduction.lean) · [Circuit](UnitaryQFT/Circuit/) |
| Fourier identities, approximation errors and normalization | [Fourier](UnitaryQFT/Fourier/) · [Quantum](UnitaryQFT/Quantum/) · [Inverse](UnitaryQFT/Inverse/) |
| Binary decoding and Fourier-label recovery | [Decoder](UnitaryQFT/Decoder/) · [Encoding](UnitaryQFT/Encoding/) · [Subword](UnitaryQFT/Subword/) |
| Reversible multiplication and phase gradients | [Arithmetic](UnitaryQFT/Arithmetic/) |
| Individual and batched product phases | [Product](UnitaryQFT/Product/) · [Phases](UnitaryQFT/Phases/) · [Shifts](UnitaryQFT/Shifts/) |
| Cyclic checks and their graph construction | [FixedChecks](UnitaryQFT/Product/FixedChecks.lean) · [Network search](UnitaryQFT/GraphProgram/Verified.lean) · [Ramanujan](UnitaryQFT/Product/Ramanujan.lean) · [CSLib Frontier](UnitaryQFT/Frontier/) |
| Classical preprocessing and gate-list costs | [Classical](UnitaryQFT/Classical/) |
| Uniform encoders and their wiring | [Encoder](UnitaryQFT/Encoder/) |
| Reversible computations and the circuits for phase batches | [Logic](UnitaryQFT/Logic/) · [Wired](UnitaryQFT/Wired/) · [Arguments](UnitaryQFT/Arguments/) · [BitPlans](UnitaryQFT/BitPlans/) · [Pivots](UnitaryQFT/Pivots/) · [Payloads](UnitaryQFT/Payloads/) |
| Signed product batches and sparse record routing | [Outer](UnitaryQFT/Outer/) · [Compact](UnitaryQFT/Compact/) · [Replicate](UnitaryQFT/Replicate/) · [Ordered replies](UnitaryQFT/Gather/) |
| Sorting and reading the inverse-power tables | [Order](UnitaryQFT/Order/) · [Select](UnitaryQFT/Select/) · [Digits](UnitaryQFT/Digits/) |
| Coherent inverse powers and the corrected product batch | [Sampling](UnitaryQFT/Sampling/) · [Unary](UnitaryQFT/Unary/) · [Slot](UnitaryQFT/Slot/) · [Correction](UnitaryQFT/Correction/) |
| Short products and coherent Taylor approximation | [Inner](UnitaryQFT/Inner/) · [Series](UnitaryQFT/Series/) · [Small](UnitaryQFT/Small/) · [Small phases](UnitaryQFT/Strips/) · [Local circuits](UnitaryQFT/Drawing/) · [Row selection](UnitaryQFT/Gaps/) · [Sample weights](UnitaryQFT/Lottery/) |
| Small phases on pairs of fractions | [Allocation and averaging](UnitaryQFT/Events/) · [Circuit and error bound](UnitaryQFT/Routing/Generate.lean) |
| Product and Fourier seed generation and calibration | [SeedMaker](UnitaryQFT/SeedMaker/) · [Bootstrap](UnitaryQFT/Bootstrap/) · [Calibration](UnitaryQFT/Calibration/) |
| Final calibration, overlapping blocks and controlled output lists | [Amplifier](UnitaryQFT/Amplifier/) · [Listing](UnitaryQFT/Listing/) |
| Subword transforms and their normalization | [Layer](UnitaryQFT/Layer/) |
| Full product phases and Fourier transforms on each word | [Wide](UnitaryQFT/Wide/) · [Words](UnitaryQFT/Words/) |
| Two layers, retained phases and comparison loss | [Banks](UnitaryQFT/Banks/) · [Retain](UnitaryQFT/Retain/) · [Crossing](UnitaryQFT/Crossing/) · [Tiles](UnitaryQFT/Tiles/) |
| Taylor coefficients and sampling | [Multiplicity](UnitaryQFT/Multiplicity/) · [Quotients](UnitaryQFT/Quotients/) · [PiTable](UnitaryQFT/PiTable/) · [Circle](UnitaryQFT/Circle/) |
| Omitted phases and window tests | [BitPairs](UnitaryQFT/BitPairs/) · [Grouped](UnitaryQFT/Grouped/) · [Aligned](UnitaryQFT/Aligned/) · [Probes](UnitaryQFT/Probes/) · [Views](UnitaryQFT/Views/) · [Panels](UnitaryQFT/Panels/) · [Distant](UnitaryQFT/Distant/) |
| Sampling costs and weights of the omitted phases | [Checks](UnitaryQFT/Checks/) · [Payment](UnitaryQFT/Payment/) |
| Omitted phases and assembly of the short transform | [Omitted](UnitaryQFT/Omitted/) · [Sandwich](UnitaryQFT/Sandwich/) |
| Fast integer arithmetic and inverse powers | [Fast](UnitaryQFT/Fast/) · [Recenter](UnitaryQFT/Recenter/) · [Reciprocal](UnitaryQFT/Reciprocal/) |
| Assembly and cost of the finite circuits | [Main.lean](UnitaryQFT/Main.lean) · [Synthesis](UnitaryQFT/Synthesis/) |

## Reproducing the checks

Clone the full repository. The project imports shared definitions and proofs from [the adaptive library](../../adaptive/) by relative path. With Elan installed, run the following from the repository root.

```sh
cd measurement-free/lean
lake exe cache get
./scripts/check.sh
```

The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean 4.24.0 and the Mathlib revision. The script runs four checks.

1. Compare every source file with [the list of imports](UnitaryQFT.lean) and build the library.
2. [Audit the theorem statements and axiom dependencies](scripts/Audit.lean). The only permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.
3. [Replay the proofs](scripts/Replay.lean) in Lean’s kernel starting from external dependencies. This includes the imported modules of the adaptive library.
4. [Run the execution tests](scripts/Smoke.lean), covering circuit generation, arithmetic, sampling, routing and the treatment of invalid inputs.

The audit checks the statement of [`optimal_precision`](UnitaryQFT/Precision/LowerBound.lean#L100) for both transforms, including the lower bound with arbitrarily many auxiliary qubits. The circuit bounds have no masking, sampling or synthesis premises. It also checks the auxiliary conditional results with their hypotheses visible.

The audit also checks the lower bound on the [expected $T$-count](UnitaryQFT/TCount/Optimal.lean#L48) for protocols with unbounded stopping times, including the [finite-size test](UnitaryQFT/TCount/Finite.lean).
