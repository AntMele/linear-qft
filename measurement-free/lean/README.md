# Unitary QFT · Lean 4 proofs

[Paper](../paper/measurement-free-qft.pdf) · [LaTeX source](../paper/main.tex) · [Proof map](ProofMap.md) · [Main statements](UnitaryQFT/Paper/Accuracy.lean)

**Partial formalization of *A linear-size quantum Fourier transform at exponential accuracy*.** Lean checks the approximation guarantee for the ideal construction and the gate lower bounds. The upper bounds for circuits over Hadamard, $T$ and CNOT are conditional. The full Theorem I.1 remains open in Lean.

## What Lean proves

* **Accuracy.** For any $n$ and $\varepsilon>0$, [`Dyadic.ideal_arbitrary`](UnitaryQFT/Paper/Accuracy.lean) gives an explicit trace-preserving channel within diamond distance $\varepsilon$ of the $n$-qubit QFT. This construction uses ideal word operations, state preparations and the exact comparison overlap. The theorem places no bound on their implementation cost.
* **Lower bounds.** Any circuit over Hadamard, $T$ and CNOT with diamond error below one uses at least $n$ gates for the [QFT](UnitaryQFT/Bounds/Lower.lean) or the [controlled QFT](UnitaryQFT/Bounds/ControlledLower.lean), even when work registers are discarded. Each gate in this alphabet can change at most one computational-basis bit. The paper's $n/2$ argument applies to a larger gate set.
* **Conditional upper bounds.** Given [`Dyadic.FiniteImplementation`](UnitaryQFT/Paper/Accuracy.lean), Lean proves the gate, auxiliary-qubit and error bounds for both transforms. The same circuit satisfies the joint operator-norm and diamond-norm bounds. At $\varepsilon=2^{-n}$, [`Dyadic.finite_exponential`](UnitaryQFT/Paper/Accuracy.lean) bounds the gates and all auxiliary qubits by $Cn$ for a constant $C$ independent of $n$.

## What remains open

To prove the upper bound we must still construct the short circuit in [`Realization`](UnitaryQFT/Paper/Construction.lean) with linear cost. In particular, we need to implement the normalized comparison layers and their coherent average over the finite gate set. The proofs of the individual error estimates do not supply that circuit. We must also prove the deterministic classical running time for generating its gate list. The [proof map](ProofMap.md) identifies these gaps by section.

## Reproducing the checks

Clone the full repository. The project imports shared definitions and proofs from [the adaptive library](../../adaptive/) by relative path. With Elan installed, run the following from the repository root.

```sh
cd measurement-free/lean
lake exe cache get
./scripts/check.sh
```

The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean 4.24.0 and the Mathlib revision. The script compares the source inventory with [the list of imports](UnitaryQFT.lean), builds the library, [checks the theorem statements and axiom dependencies](scripts/Audit.lean), and [replays the proofs](scripts/Replay.lean) in Lean's kernel starting from external dependencies. It includes the imported modules of the adaptive library. The only permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.

The audit rejects incomplete proofs. It checks the conditional theorems with their hypotheses visible. Removing a hypothesis requires a proof of the corresponding claim.
