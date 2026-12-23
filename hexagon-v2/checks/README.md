# Hexagon v2 · Numerical checks

[Paper](../paper/optimal-qft.pdf) · [Lean proofs](../lean/) · [Overview](../)

Run the [19 checks](run_all.py) from this directory with Python 3 and NumPy.

```sh
python3 -B run_all.py
```

The runner stops at the first failure and prints `All finite checks passed.` on success. Each script can also run independently. Keep Python assertions enabled.

| Calculation | Scripts |
| --- | --- |
| Block decomposition and overlapping words | [Arithmetic](arithmetic.py), [overlap](overlap.py), [parallel schedule](uniform_depth.py) |
| Short transforms | [Reader](reader.py), [preparation](preparation.py), [comparison](checker.py), [two projections](double.py), [composition](whole.py), [combined circuit](combined.py) |
| Decoding and interval arithmetic | [Votes](decoder.py), [intervals](intervals.py) |
| Corrections and routing | [Orbit sums](orbit_rows.py), [witness weights](witness_weight.py) |
| Classical generation | [Generation](generation.py), [preprocessing](preprocessing.py) |
| Lower bounds | [Four-qubit witness, precision and influence](lower_bounds.py) |
| Earlier variants retained for comparison | [Depth](depth.py), [parallel transforms](parallel.py), [unequal words](blocked_overlap.py) |

These tests cover small instances. See the [proof map](../lean/ProofMap.md) for the scope of the formal results.
