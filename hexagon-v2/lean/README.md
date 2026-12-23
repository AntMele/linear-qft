# Hexagon v2 · Lean 4

[Paper](https://hexagonmath.org/2612.05861v2) · [Main theorem](HexagonV2/Main.lean) · [Proof map](ProofMap.md) · [Numerical checks](../checks/) · [Overview](../)

Start with [optimal_resources](HexagonV2/Main.lean#L38-L48). For $n\ge4$ and $0<\varepsilon<1$, each transform (ordinary or controlled) has a circuit that achieves both optimal size and optimal depth. The [construction theorem](HexagonV2/Construction.lean) also covers the circuit that reuses its auxiliary registers.

## How to read the proof

1. [Short transforms](HexagonV2/Words/List.lean) use two stages of amplification. [Overlapping words](HexagonV2/Arrange/Layer.lean) reduce the full transform to two batches and a missing phase.
2. [The diagonal tests](HexagonV2/Combinations/Representation.lean) produce that correction. [Their gate and depth bounds](HexagonV2/Combinations/Size.lean) cover routing, comparisons, table reads and uncomputation.
3. [The correction theorem](HexagonV2/Combinations/Correction.lean) closes the implementation hypothesis. [The two constructions](HexagonV2/Construction.lean) then give both layouts, including controls.
4. [Simultaneous optimality](HexagonV2/Simultaneous/Optimal.lean) compares one numbered list and its own schedule with both minima.

The formal implementation uses the [existing word generator](HexagonV2/Checks/Seeds.lean) for individual short preparations and [wider random keys](HexagonV2/Factorial/Cut.lean) for the factorial weights. The gate and depth theorems do not assume any unproved circuit-cost bound. The deterministic quasilinear **classical generation time** in the manuscript is a separate claim and is not certified by these theorems.

The [proof map](ProofMap.md) lists the intermediate results, including the continuous gate set, the expected adaptive $T$-count and the parts of classical generation currently checked in Lean.

## Reproducing the checks

Use a full clone of the repository. The [Lake project](lakefile.toml) imports [the earlier unitary library](../../measurement-free/lean/) and [the adaptive library](../../adaptive/). The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean and its dependencies.

From this directory, with [Elan](https://github.com/leanprover/elan#installation) installed, run

```sh
lake exe cache get
./scripts/check.sh
```

The [script](scripts/check.sh) stops on the first failure. It runs the following steps in order.

1. Build the [full project](HexagonV2.lean) with Lake.
2. [Audit](scripts/Audit.lean) all imported project declarations, including private helpers, for axioms beyond `propext`, `Quot.sound` and `Classical.choice`.
3. [Replay](scripts/Replay.lean) the project proofs in Lean’s kernel, starting with the external dependencies.
4. [Run both parallel generators](scripts/Example.lean) for one qubit and one bit of precision. The example prints the gates in each layer and their binary encoding. The generators use exhaustive search, so the example is deliberately small.

A successful run ends with `All Hexagon v2 Lean checks passed.`
