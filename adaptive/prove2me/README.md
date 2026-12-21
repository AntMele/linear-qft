# Rechecking the compiler used in Section V

This standalone Lean project applies [Theorem 1 of Zhang et al.](https://prove2.me/theorems/94621996-4c34-4d52-873a-955d017a8c30)
to a circuit with a linear gate budget. See [Specialization.lean](Specialization.lean)
for the precise statement. This checks the compilation step for circuits in
the authors’ model. It does not translate the QFT circuit from the separate
Lean project into that model.

## Reproduce the check

Run these commands in this directory with Python 3, Git and Lean 4.33.1
(or elan, which reads `lean-toolchain`).

```sh
python3 prepare.py
lake exe cache get
lake build
```

The first command downloads 49 definitions and 16 accepted proofs from a
[pinned Formalpedia snapshot](https://github.com/prove2me/formalpedia/tree/919d330fa98a790175cff0dde487f3b2602b875f).
It verifies each SHA-256 digest in [sources.json](sources.json) and gives
each `solution` its original theorem name so that imports resolve to proofs.
To use a local checkout, run `python3 prepare.py /path/to/formalpedia` instead.
The generated `Definitions/`, `Theorems/` and `.lake/` directories are ignored.

[Compiler.lean](Compiler.lean) checks the axioms of Theorem 1 and
`LinearQFT.Prove2Me.compile_linear`, including their dependencies.
The build fails if either uses any axiom outside `propext`, `Classical.choice`
and `Quot.sound`.

## Sources

The [proof of Theorem 1](https://prove2.me/submissions/6a7652c1-7218-47b2-b13a-129d169e99e4)
and the [proof of Theorem 9](https://prove2.me/submissions/3e70934b-847e-4d21-8967-b83aa0306d14)
are by Robin Kothari. The Formalpedia sources are distributed under the
[Apache License 2.0](LICENSE-Formalpedia). Each file retains its author
and source link, and each modified file records the renaming.
