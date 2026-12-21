# Unitary QFT · Lean 4 proofs

[Paper](../paper/measurement-free-qft.pdf) · [LaTeX source](../paper/main.tex) · [Proof map](ProofMap.md) · [Source folders](#source-folders) · [Build instructions](#reproducing-the-checks)

**Theorem I.1 is partially formalized.** Lean proves the error and workspace bounds for the QFT and its controlled version with a larger gate count. At diamond error $2^{-n}$, the verified upper bound is $O(n^2)$ gates and $O(n)$ auxiliary qubits. The linear gate count in the paper still depends on two circuit constructions.

## What Lean proves

* **Finite circuits.** Let $m=\lceil\log_2(1/\varepsilon)\rceil$ and $b=m+\lceil\log_2(2n)\rceil$. For every $n\ge1$ and $0<\varepsilon<1$, [`FiniteWidth.space_upper`](UnitaryQFT/Synthesis/Space.lean) gives measurement-free circuits over Hadamard, $T$ and CNOT with $O((n+m)b)$ gates and $O(b)$ auxiliary qubits. For each transform, the same circuit has joint operator error at most $\varepsilon/2$ and diamond error at most $\varepsilon$ after the auxiliary qubits are discarded.
* **Lower bounds.** Any such circuit with diamond error below one uses at least $n$ gates for the [QFT](UnitaryQFT/Bounds/Lower.lean) or the [controlled QFT](UnitaryQFT/Bounds/ControlledLower.lean). Each gate in this alphabet can change at most one computational-basis bit. The paper's $n/2$ argument applies to a larger gate set.
* **Ideal construction.** [`Dyadic.ideal_arbitrary`](UnitaryQFT/Paper/Accuracy.lean) proves the diamond-norm guarantee for the ideal channel at arbitrary input widths. It uses ideal word operations, state preparations and the exact comparison overlap.
* **Binary decoding.** For sufficiently large $k$, [`Voting.physical_direct`](UnitaryQFT/Decoder/VoteCircuit.lean) gives a systematic encoder of length at most $4k$ using $O(k)$ gates and a decoder using $O(k\log\log k)$ gates. With independent flip probabilities at most $2^{-48}$, the failure probability is at most $k^{-5}$ uniformly over messages.
* **Coherent erasure.** [`Readout.physical_erasure`](UnitaryQFT/Synthesis/PhysicalErase.lean) gives a circuit that erases the labels of $k$ Fourier states of $q$ qubits each with joint error at most $1/12$ on the labeled subspace. For the dyadic sizes used in the proof, it takes $O(kq\log\log k)$ gates.

## What remains open

[`circuit_bounds_of_passes`](UnitaryQFT/Synthesis/Compressed.lean) proves the quantum bounds of Theorem I.1 **conditional on two hypotheses**. They imply $O(n+m)$ gates and $O(b)$ auxiliary qubits for both transforms, with the two error guarantees above.

1. **Appendix F.** Implement the two [sparse voting passes](UnitaryQFT/Decoder/VotePasses.lean) within their per-scale budgets, including the routing of records across colors and their reassignment in the backward pass. This would remove the extra factor $\log\log k$ in the decoder.
2. **Appendices G and H.** Construct the [cyclic tests and their circuits](UnitaryQFT/Product/Cyclic.lean) that give the phase $\exp(2\pi ixy/2^s)$ on two $s$-bit registers with $O(s)$ gates and joint error at most $2^{-s}$. The [direct implementation](UnitaryQFT/Product/Schoolbook.lean) achieves this accuracy using $O(s^2)$ gates and $O(s)$ auxiliary qubits.

The deterministic quasilinear time bound for generating the gate list is a separate open claim in Lean. The reduction above allows product phases on the full short register, where Appendix G allows exponential classical time. See the [proof map](ProofMap.md) for the construction with smaller registers.

## Source folders

| What to look for | Where to start |
| --- | --- |
| Error criteria and resource bounds | [Paper](UnitaryQFT/Paper/) · [Bounds](UnitaryQFT/Bounds/) |
| Reduction to short transforms, control and routing | [Reduction.lean](UnitaryQFT/Reduction.lean) · [Circuit](UnitaryQFT/Circuit/) |
| Fourier identities, approximation errors and normalization | [Fourier](UnitaryQFT/Fourier/) · [Quantum](UnitaryQFT/Quantum/) · [Inverse](UnitaryQFT/Inverse/) |
| Binary decoding and Fourier-label recovery | [Decoder](UnitaryQFT/Decoder/) · [Encoding](UnitaryQFT/Encoding/) · [Subword](UnitaryQFT/Subword/) |
| Individual and batched product phases | [Product](UnitaryQFT/Product/) · [Phases](UnitaryQFT/Phases/) · [Shifts](UnitaryQFT/Shifts/) |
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
