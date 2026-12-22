# Unitary QFT · Lean 4 proofs

[Paper](../paper/measurement-free-qft.pdf) · [LaTeX source](../paper/main.tex) · [Proof map](ProofMap.md) · [Source folders](#source-folders) · [Build instructions](#reproducing-the-checks)

**Lean proves the optimal gate count for the QFT and the controlled QFT.** For $n\ge4$ and $0<\varepsilon<1$, [`optimal_precision`](UnitaryQFT/Precision/LowerBound.lean#L100) gives matching upper and lower bounds of order $n+\log(1/\varepsilon)$. At diamond error $2^{-n}$, [`optimal_exponential`](UnitaryQFT/Paper/Linear.lean) gives a single constant $C$ such that at most $Cn$ gates and $Cn$ auxiliary qubits suffice for all $n\ge1$. Each transform requires at least $n$ gates over the stated alphabet. [`optimal_rate`](UnitaryQFT/Paper/Linear.lean) extends this to $2^{-cn}$ for any fixed $c>0$. The proofs use only Lean’s standard axioms.

## What Lean proves

* **Arbitrary accuracy.** Let $m=\lceil\log_2(1/\varepsilon)\rceil$ and $b=m+\lceil\log_2(2n)\rceil$. For every $n\ge1$ and $0<\varepsilon<1$, [`linear_gate_bound`](UnitaryQFT/Paper/Linear.lean) gives measurement-free circuits over Hadamard, $T$ and CNOT with $O(n+m)$ gates and $O(b)$ auxiliary qubits. For each transform, the [same circuit](UnitaryQFT/Paper/Statement.lean) has joint operator error at most $\varepsilon/2$ and diamond error at most $\varepsilon$ after the auxiliary qubits are discarded.
* **Lower bounds.** Any such circuit with diamond error below one uses at least $n$ gates for the [QFT](UnitaryQFT/Bounds/Lower.lean) or the [controlled QFT](UnitaryQFT/Bounds/ControlledLower.lean). Each gate in this alphabet can change at most one computational-basis bit. For $n\ge4$, the [Lean proof of Appendix N](UnitaryQFT/Precision/LowerBound.lean#L100) also gives the matching lower bound in $\varepsilon$.
* **Adaptive $T$-count.** For $n\ge4$ and $0<\varepsilon<1$, [Theorem I.2](UnitaryQFT/TCount/Optimal.lean) proves a matching $\Theta(n+\log(1/\varepsilon))$ bound on the expected $T$-count. The lower bound holds for the uniform distribution on basis inputs. The [proof](UnitaryQFT/TCount/) includes unbounded stopping times and a [four-qubit test](UnitaryQFT/TCount/Finite.lean) for the finite sizes.
* **Ideal construction.** [`Dyadic.ideal_arbitrary`](UnitaryQFT/Paper/Accuracy.lean) proves the diamond-norm guarantee for the ideal channel at arbitrary input widths. It uses ideal word operations, state preparations and the exact comparison overlap.
* **Binary decoding.** For sufficiently large $k$, [`Voting.physical_linear`](UnitaryQFT/Synthesis/LinearReadout.lean) gives a systematic encoder of length at most $4k$. Both encoding and decoding use $O(k)$ gates. With independent flip probabilities at most $2^{-48}$, the probability that decoding fails for any message is at most $k^{-5}$.
* **Coherent erasure.** [`Readout.linear_physical`](UnitaryQFT/Synthesis/LinearReadout.lean) erases the labels of $k$ Fourier states of $q$ qubits each with joint error at most $1/12$ on the labeled subspace. At the dyadic sizes used in the proof, it takes $O(kq)$ gates.
* **Cyclic checks.** [`Fixed.fixed_rate`](UnitaryQFT/Product/FixedChecks.lean) gives checks for pairs of Fourier labels whose combined weight is at most a fixed fraction of the array size. Both checks have linear arithmetic cost. The proof uses [bipartite Ramanujan graphs](UnitaryQFT/Frontier/).
* **Gate lists.** [The generator](UnitaryQFT/Classical/Generate.lean) takes only $n$ and $m$. It tries increasing gate and workspace budgets until both lists pass an exact test. [`Generate.uniform`](UnitaryQFT/Classical/Uniform.lean) proves termination with $O(n+m)$ gates and $O(b)$ auxiliary qubits and verifies both error bounds for the returned circuits.
* **Classical costs.** Given the lists, [`Generate.serialize`](UnitaryQFT/Classical/Uniform.lean) bounds the number of bit transitions needed to write them by $O(n\log(2n)+m\log(2m))$ for $m\ge1$. The [proof map](ProofMap.md#4-classical-preprocessing) also covers the short-register tables, the cyclic checks and the translation of wire indices.

## How the linear bound follows

[The final proof](UnitaryQFT/Paper/Linear.lean) combines two estimates. Both are proved in Lean.

1. For the mask in Appendix G, [`Fixed.transcript`](UnitaryQFT/Product/BandMask.lean) proves the circuit cost, uniform error and both Fourier tail bounds for the same construction.
2. For the Taylor correction in Appendix K, [`Fixed.linear_selection`](UnitaryQFT/Product/DigitLinear.lean) samples the terms with [probability error at most $2^{-29s}$ per term](UnitaryQFT/Product/DigitTrial.lean). The [batched lookups](UnitaryQFT/Product/LabelLinear.lean) allow repeated addresses and use $O(s)$ gates in total.

Together these estimates give a [linear circuit for the product phase](UnitaryQFT/Product/FixedUpper.lean) and hence [both Fourier transforms](UnitaryQFT/Synthesis/LinearReadout.lean). The constants can be very large.

## What remains open

**The deterministic quasilinear generation time in Theorem I.1 remains unverified.** The [exhaustive search](UnitaryQFT/Classical/SearchSize.lean) proves computability and exceeds the paper's time budget. [Section V](UnitaryQFT/Listing/Uniform.lean) now has an executable generator for both output streams. Once a short transform is supplied, Lean bounds the remaining work, including the overlapping calls, control and serialization, by $O(n\log(2n)+m\log(2m))$. Given both seed circuits, [table generation](UnitaryQFT/Calibration/Joint.lean) computes the three calibration polynomials in linear bit cost. [Appendix M](UnitaryQFT/Recenter/Generate.lean) then needs just one high-precision number for all three inverse-power tables. Generating these tables takes quasilinear time. [The final calibration](UnitaryQFT/Amplifier/Generate.lean) takes an explicit list whose zero block approximates $(7/8)(63/64)^3 F_{2^P}$ and emits the short transform, at an additional $O(P\log(2P))$ bit cost for a linear-size input. The outstanding step is to generate that scaled block within the time bound, including the seed lists, coherent use of the tables and internal wiring.

## Source folders

| What to look for | Where to start |
| --- | --- |
| Optimal gate count and the three-qubit threshold | [Precision](UnitaryQFT/Precision/) |
| Error criteria and resource bounds | [Paper](UnitaryQFT/Paper/) · [Bounds](UnitaryQFT/Bounds/) |
| Expected $T$-count with adaptive measurements | [TCount](UnitaryQFT/TCount/) · [Optimal.lean](UnitaryQFT/TCount/Optimal.lean) |
| Reduction to short transforms, control and routing | [Reduction.lean](UnitaryQFT/Reduction.lean) · [Circuit](UnitaryQFT/Circuit/) |
| Fourier identities, approximation errors and normalization | [Fourier](UnitaryQFT/Fourier/) · [Quantum](UnitaryQFT/Quantum/) · [Inverse](UnitaryQFT/Inverse/) |
| Binary decoding and Fourier-label recovery | [Decoder](UnitaryQFT/Decoder/) · [Encoding](UnitaryQFT/Encoding/) · [Subword](UnitaryQFT/Subword/) |
| Reversible multiplication and phase gradients | [Arithmetic](UnitaryQFT/Arithmetic/) |
| Individual and batched product phases | [Product](UnitaryQFT/Product/) · [Phases](UnitaryQFT/Phases/) · [Shifts](UnitaryQFT/Shifts/) |
| Cyclic checks and their graph construction | [FixedChecks](UnitaryQFT/Product/FixedChecks.lean) · [Ramanujan](UnitaryQFT/Product/Ramanujan.lean) · [CSLib Frontier](UnitaryQFT/Frontier/) |
| Classical preprocessing and gate-list costs | [Classical](UnitaryQFT/Classical/) · [Calibration](UnitaryQFT/Calibration/) |
| Final calibration, overlapping blocks and controlled output lists | [Amplifier](UnitaryQFT/Amplifier/) · [Listing](UnitaryQFT/Listing/) |
| Fast integer arithmetic and inverse-power tables | [Fast](UnitaryQFT/Fast/) · [Recenter](UnitaryQFT/Recenter/) |
| Assembly and cost of the finite circuits | [Main.lean](UnitaryQFT/Main.lean) · [Synthesis](UnitaryQFT/Synthesis/) |

## Reproducing the checks

Clone the full repository. The project imports shared definitions and proofs from [the adaptive library](../../adaptive/) by relative path. With Elan installed, run the following from the repository root.

```sh
cd measurement-free/lean
lake exe cache get
./scripts/check.sh
```

The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean 4.24.0 and the Mathlib revision. The script compares the source inventory with [the list of imports](UnitaryQFT.lean), builds the library, [checks the theorem statements and axiom dependencies](scripts/Audit.lean), and [replays the proofs](scripts/Replay.lean) in Lean's kernel starting from external dependencies. It includes the imported modules of the adaptive library. The script then runs [23 execution tests](scripts/Smoke.lean), including correct and incorrect one-qubit circuits, the controlled transform, a translated CNOT, the overlapping scan with a shorter final block, a four-qubit Fourier calibration and exact integer arithmetic. The only permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.

The audit checks the statement of [`optimal_precision`](UnitaryQFT/Precision/LowerBound.lean#L100) for both transforms, including the lower bound with arbitrarily many auxiliary qubits. The circuit bounds have no masking, sampling or synthesis premises. It also checks the auxiliary conditional results with their hypotheses visible.

The audit also checks the lower bound on the [expected $T$-count](UnitaryQFT/TCount/Optimal.lean) for protocols with unbounded stopping times, including the [finite-size test](UnitaryQFT/TCount/Finite.lean).
