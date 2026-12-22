# Optimal Approximate Quantum Fourier Transform

Lean 4 proofs for the second Hexagon manuscript. Start with the [entry points](lean/HexagonV2.lean). The project shares the circuit semantics and the earlier proofs in this repository.

## What Lean checks

Write $m=\lceil\log_2(1/\varepsilon)\rceil$. For the lower bounds we assume $n\ge4$ and $0<\varepsilon<1$.

| Result | Lean entry point |
| --- | --- |
| The minimum number of Hadamard, $T$ and CNOT gates is $\Theta(n+m)$ for the ordinary and controlled QFT. | [gate_count](lean/HexagonV2/Gates/Optimal.lean) |
| At error $2^{-n}$ both minima lie between $2n-5$ and a constant times $n$. | [exponential_accuracy](lean/HexagonV2/Gates/Optimal.lean) |
| The verified serial generator produces both lists with $O(m+\log(2n))$ auxiliary qubits and joint and diamond error bounds. | [serial_generator](lean/HexagonV2/Gates/Optimal.lean) |
| Every schedule of depth $d$ satisfies $\lceil\log_2(n+m)\rceil\le d+5$. | [ordinary_depth and controlled_depth](lean/HexagonV2/Depth/Lower.lean) |
| Even with arbitrary one- and two-qubit unitaries, $\lfloor n/2\rfloor\le12\cdot2^d$ and $\lfloor n/2\rfloor\le12+g_2$, where $g_2$ counts just the two-qubit gates. | [continuous_lower](lean/HexagonV2/Depth/Continuous.lean) |
| The optimal expected adaptive $T$ count is $\Theta(n+m)$, including the lower bound averaged over basis inputs. | [expected_T](lean/HexagonV2/Gates/Adaptive.lean) |

The [minimum](lean/HexagonV2/Gates/Minimum.lean) is over all finite gate lists with any number of zero-initialized work qubits. We trace out those qubits when evaluating the channel. Gates in a [layer](lean/HexagonV2/Gates/Layers.lean) must act on disjoint wires, including controls.

## The new construction

* [Coordinates](lean/HexagonV2/Overlap/Coordinates.lean) proves that preparing the overlapping words and recombining the outputs are bijections on the entire computational basis.
* [Phase](lean/HexagonV2/Overlap/Phase.lean) proves the exact correction identity for any number of words, including signed high digits and modular offsets.

**Scope.** The gate upper bound above uses the [existing serial generator](../measurement-free/lean/UnitaryQFT/Sandwich/Algorithm.lean). The proofs for the new overlapping-word circuit are in progress. A simultaneous linear-size and logarithmic-depth implementation, its successive-block variant and the classical generation time still require separate proofs.

## Reproduce the checks

Clone the entire repository. The Lake project imports the sibling packages in `adaptive` and `measurement-free/lean`. The [toolchain](lean/lean-toolchain) and [manifest](lean/lake-manifest.json) pin Lean and its dependencies.

```sh
cd hexagon-v2/lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

[Audit.lean](lean/scripts/Audit.lean) checks the imported project declarations, including private helpers. It fails on any axiom outside `propext`, `Quot.sound` and `Classical.choice`, and reports the dependencies of the named results.
