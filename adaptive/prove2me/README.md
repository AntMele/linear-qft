# Compiling the adaptive QFT into Clifford+T gates

[`clifford_t_qft`](Bridge/Main.lean) proves the claim at the end of Section V.
For every fixed inverse-polynomial accuracy $\varepsilon$ and all sufficiently
large $n$, there is an adaptive circuit with $O(n)$ gates from
$\{H,T,\mathrm{CNOT}\}$ and diamond-norm error at most $\varepsilon$.
The gate bound holds for every measurement history and counts only unitary gates.
We make no claim here about the number of measurements, auxiliary qubits or
classical operations after compilation.

The proof starts from the [scheduled QFT](../LinearQFT/Uniform/Results.lean).
It [translates the circuit](Bridge/Physical.lean) into the model of
[Zhang et al.](https://prove2.me/theorems/94621996-4c34-4d52-873a-955d017a8c30)
and [applies their Theorem 1](Specialization.lean). The intermediate theorem
[`compile_scheduled`](Bridge/Main.lean) bounds the additional error by
$\varepsilon/2$. We check the final error both on density operators with a
reference and on the full trace-norm unit ball. See the
[proof map](../docs/ProofMap.md#adaptive-compilation) for details.

## Reproduce the check

To verify **both the main adaptive proof and this compilation proof**, run
`./check-adaptive.sh` from the [repository root](../../README.md#adaptive-qft).

To check only the compilation proof, run these commands in `adaptive/prove2me/`
with Python 3, Git and Lean 4.33.1 (or Elan, which reads `lean-toolchain`).

```sh
python3 prepare.py
lake exe cache get
lake build
```

The first command copies the 159 QFT modules needed for the proof from
[`../LinearQFT`](../LinearQFT/), applies the [Lean 4.33.1 compatibility changes](lean433.patch)
to the copies and checks the resulting files against a pinned SHA-256 digest.
The original Lean 4.24 project is unchanged.

It also downloads 49 definitions and 16 accepted proofs from a
[pinned Formalpedia snapshot](https://github.com/prove2me/formalpedia/tree/919d330fa98a790175cff0dde487f3b2602b875f).
It caches the original files in `.lake/formalpedia/`, verifies each SHA-256
digest against [sources.json](sources.json) on every run and gives
each `solution` its original theorem name so that imports resolve to proofs.
To use a local checkout, run `python3 prepare.py /path/to/formalpedia` instead.
Git ignores the generated `Definitions/`, `Theorems/`, `LinearQFT/` and `.lake/` directories.

[Compiler.lean](Compiler.lean) checks the statement of `clifford_t_qft` and audits
the axioms of the compiler, translation and final theorem. The build fails if
any proof they depend on uses an axiom outside `propext`, `Classical.choice`
and `Quot.sound`.

## Sources

The [proof of Theorem 1](https://prove2.me/submissions/6a7652c1-7218-47b2-b13a-129d169e99e4)
and the [proof of Theorem 9](https://prove2.me/submissions/3e70934b-847e-4d21-8967-b83aa0306d14)
are by Robin Kothari. The Formalpedia sources are distributed under the
[Apache License 2.0](LICENSE-Formalpedia). Each file retains its author
and source link, and each modified file records the renaming.
