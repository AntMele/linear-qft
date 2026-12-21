# Bipartite Ramanujan graphs

The nine Lean files in this directory are adapted from [CSLib Frontier at revision 78e06e9](https://github.com/cslib-community/cslib-frontier/tree/78e06e94cc0d92f43379e8ba34933968cde7bf40/CslibFrontier/Foundations), under the [Apache License 2.0](LICENSE). The original authors are Karn Seth, Samuel Schlesinger, Edward Lockhart and Davide Paglieri. Each file retains its authorship notice and identifies the corresponding upstream module.

We use [the formalization of the Marcus–Spielman–Srivastava theorem](https://github.com/cslib-community/cslib-frontier/blob/78e06e94cc0d92f43379e8ba34933968cde7bf40/CslibFrontier/Foundations/Combinatorics/Expander/MarcusSpielmanSrivastava.lean). For every degree $d\ge 3$ and every $i\ge 0$, it gives a bipartite Ramanujan graph with $2^i d$ vertices on each side. [Ramanujan.lean](../Product/Ramanujan.lean) extracts the properties used by the cyclic checks.

The local version runs on Lean 4.24.0 with the repository's pinned Mathlib. We changed imports, adapted proofs to the earlier polynomial and matrix APIs, and retained the results needed for the graph construction. The [project checks](../../scripts/check.sh) include these files in both the axiom audit and the kernel replay.

The existence theorem suffices for the circuit size bound. It gives no running time for finding the graphs.
