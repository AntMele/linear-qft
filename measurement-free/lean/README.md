# Unitary QFT · Lean 4 proofs

[Paper](../paper/measurement-free-qft.pdf) · [LaTeX source](../paper/main.tex) · [Proof map](ProofMap.md) · [Source folders](#source-folders) · [Build instructions](#reproducing-the-checks)

**Theorem I.1 is partially formalized.** For the QFT and controlled QFT at diamond error $2^{-n}$, Lean verifies two different circuits. One has a [subquadratic gate count](UnitaryQFT/Synthesis/Subquadratic.lean) and uses $O(n^{\log_2 3})$ gates and auxiliary qubits. The other uses [linear workspace](UnitaryQFT/Synthesis/Space.lean) and $O(n^2)$ gates. The linear gate upper bound remains conditional on the masking and Taylor sampling bounds in Appendices G and K.

## What Lean proves

* **Finite circuits.** Let $m=\lceil\log_2(1/\varepsilon)\rceil$ and $b=m+\lceil\log_2(2n)\rceil$. For every $n\ge1$ and $0<\varepsilon<1$, [`FiniteWidth.space_upper`](UnitaryQFT/Synthesis/Space.lean) gives measurement-free circuits over Hadamard, $T$ and CNOT with $O((n+m)b)$ gates and $O(b)$ auxiliary qubits. For each transform, the same circuit has joint operator error at most $\varepsilon/2$ and diamond error at most $\varepsilon$ after the auxiliary qubits are discarded.
* **Lower bounds.** Any such circuit with diamond error below one uses at least $n$ gates for the [QFT](UnitaryQFT/Bounds/Lower.lean) or the [controlled QFT](UnitaryQFT/Bounds/ControlledLower.lean). Each gate in this alphabet can change at most one computational-basis bit. The paper's $n/2$ argument applies to a larger gate set.
* **Ideal construction.** [`Dyadic.ideal_arbitrary`](UnitaryQFT/Paper/Accuracy.lean) proves the diamond-norm guarantee for the ideal channel at arbitrary input widths. It uses ideal word operations, state preparations and the exact comparison overlap.
* **Binary decoding.** For sufficiently large $k$, [`Voting.physical_linear`](UnitaryQFT/Synthesis/LinearReadout.lean) gives a systematic encoder of length at most $4k$. Both encoding and decoding use $O(k)$ gates. With independent flip probabilities at most $2^{-48}$, the probability that decoding fails for any message is at most $k^{-5}$.
* **Coherent erasure.** [`Readout.linear_physical`](UnitaryQFT/Synthesis/LinearReadout.lean) erases the labels of $k$ Fourier states of $q$ qubits each with joint error at most $1/12$ on the labeled subspace. At the dyadic sizes used in the proof, it takes $O(kq)$ gates.
* **Cyclic checks.** [`Fixed.fixed_rate`](UnitaryQFT/Product/FixedChecks.lean) gives checks for pairs of Fourier labels whose combined weight is at most a fixed fraction of the array size. Both checks have linear arithmetic cost. The proof uses [bipartite Ramanujan graphs](UnitaryQFT/Frontier/).
* **Classical costs.** Lean checks the [table updates](UnitaryQFT/Classical/TableError.lean), the [choice of subword width](UnitaryQFT/Classical/Simulation.lean) and the [cost of writing the gate list](UnitaryQFT/Classical/Listing.lean) given explicit bounds on the component algorithms.

## What remains open

[`Fixed.bounds_of_local`](UnitaryQFT/Product/FixedUpper.lean) gives both transforms with $O(n+m)$ gates and $O(b)$ auxiliary qubits under the hypothesis `LocalPhases`. It has two parts.

1. [`TranscriptMask`](UnitaryQFT/Product/MaskInput.lean) requires a linear-size circuit for the accepted amplitudes in Appendix G.3, together with the uniform error and Fourier tail bounds for those amplitudes. Lean then checks both correlations and the change of modulus.
2. [`LinearSelection`](UnitaryQFT/Product/FixedUpper.lean) requires a linear-size reversible circuit for the three flags of a sampled Taylor term in Appendix K. Lean [constructs a sampler](UnitaryQFT/Product/TinyWeights.lean) with the required probabilities using an exponential table. The linear cost is open.

[`Fixed.product_of_local`](UnitaryQFT/Product/FixedUpper.lean) proves that these two estimates suffice to implement $\exp(2\pi ixy/2^s)$ on two $s$-bit registers with $O(s)$ gates and work qubits and joint error at most $2^{-s}$. The [unconditional construction](UnitaryQFT/Arithmetic/Phase.lean) uses $O(s^{\log_2 3})$ gates and work qubits.

The deterministic quasilinear time bound for generating the gate list is a separate open claim in Lean. The reduction above allows product phases on the full short register, where Appendix G allows exponential classical time. See the [proof map](ProofMap.md) for the construction with smaller registers.

## Source folders

| What to look for | Where to start |
| --- | --- |
| Error criteria and resource bounds | [Paper](UnitaryQFT/Paper/) · [Bounds](UnitaryQFT/Bounds/) |
| Reduction to short transforms, control and routing | [Reduction.lean](UnitaryQFT/Reduction.lean) · [Circuit](UnitaryQFT/Circuit/) |
| Fourier identities, approximation errors and normalization | [Fourier](UnitaryQFT/Fourier/) · [Quantum](UnitaryQFT/Quantum/) · [Inverse](UnitaryQFT/Inverse/) |
| Binary decoding and Fourier-label recovery | [Decoder](UnitaryQFT/Decoder/) · [Encoding](UnitaryQFT/Encoding/) · [Subword](UnitaryQFT/Subword/) |
| Reversible multiplication and phase gradients | [Arithmetic](UnitaryQFT/Arithmetic/) |
| Individual and batched product phases | [Product](UnitaryQFT/Product/) · [Phases](UnitaryQFT/Phases/) · [Shifts](UnitaryQFT/Shifts/) |
| Cyclic checks and their graph construction | [FixedChecks](UnitaryQFT/Product/FixedChecks.lean) · [Ramanujan](UnitaryQFT/Product/Ramanujan.lean) · [CSLib Frontier](UnitaryQFT/Frontier/) |
| Classical preprocessing and gate-list costs | [Classical](UnitaryQFT/Classical/) |
| Assembly and cost of the finite circuits | [Main.lean](UnitaryQFT/Main.lean) · [Synthesis](UnitaryQFT/Synthesis/) |

## Reproducing the checks

Clone the full repository. The project imports shared definitions and proofs from [the adaptive library](../../adaptive/) by relative path. With Elan installed, run the following from the repository root.

```sh
cd measurement-free/lean
lake exe cache get
./scripts/check.sh
```

The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean 4.24.0 and the Mathlib revision. The script compares the source inventory with [the list of imports](UnitaryQFT.lean), builds the library, [checks the theorem statements and axiom dependencies](scripts/Audit.lean), and [replays the proofs](scripts/Replay.lean) in Lean's kernel starting from external dependencies. It includes the imported modules of the adaptive library. The only permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.

The audit rejects incomplete proofs. It checks the conditional theorems with their hypotheses visible. Removing a hypothesis requires a proof of the corresponding claim.
