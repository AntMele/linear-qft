# Optimal expected T-count

[Theorem I.2](Optimal.lean) · [Paper](../../../paper/measurement-free-qft.pdf) · [Build and audit](../../README.md#reproducing-the-checks)

For $n\ge4$ and $0<\varepsilon<1$, the optimal expected number of $T$ gates for the $n$-qubit QFT at diamond-norm error at most $\varepsilon$ is $\Theta(n+\log(1/\varepsilon))$. The upper bound holds on every run. The lower bound holds even after averaging over a uniformly random computational-basis input.

## What the theorem says

In [`Optimal.lean`](Optimal.lean), `UnitaryQFT.optimal_adaptive_T` uses the size parameter $n+\lceil\log_2(1/\varepsilon)\rceil$. Its first two conclusions give the unitary circuit and its realization as a protocol with a fixed cap on the number of $T$ gates. Its last conclusion bounds the size parameter by an absolute constant times the expected cost and compares the latter with the worst input.

A [protocol](Protocol.lean) records a Kraus operator and a $T$-count for each complete history. The squared norm of the resulting vector is the probability of that history. Each history includes any work qubits measured before they are discarded. Later operations can depend on all earlier outcomes. The sum over histories must implement a trace-preserving channel, so all runs contribute with their original probabilities, including unsuccessful attempts before a retry.

The [expectations](Expectation.lean) take values in the extended nonnegative reals. `expected` averages over the computational basis, `onInput` fixes a pure input and `worst` takes the supremum over normalized inputs. The proof allows unbounded stopping times and infinite expected cost.

## Where the proof enters

| Step in Appendix O | Lean proof |
| --- | --- |
| Allow Clifford operations, auxiliary qubits in stabilizer states, classical randomness and either outcome of a Pauli measurement | [Operations](Operations.lean) · [Gates](Gates.lean) · [Measurement](Measurement.lean) |
| Count $T$ and $T^\dagger$ once each and translate the upper bound gate by gate | [Alphabet](Alphabet.lean) · [Parallel](Parallel.lean) · [Registers](Registers.lean) · [Readout](Readout.lean) |
| Bound the number of nonzero Pauli expectations after $t$ gates by $2^{n+t}$ | [Pauli](Pauli.lean) · [Strings](Strings.lean) · [Contraction](Contraction.lean) |
| Bound the overlap with each Fourier column using the fourth powers of its Pauli expectations | [Overlap](Overlap.lean) · [Fourier](Fourier.lean) |
| Test the output phase for inputs congruent to one modulo sixteen | [Integer](Integer.lean) · [Test](Test.lean) · [Precision](Precision.lean) |
| Average both estimates over outcomes and inputs | [Average](Average.lean) |
| Force a positive probability of using at least one $T$ gate for every $n\ge4$ | [Certificate](Certificate.lean) · [Witness](Witness.lean) · [Padding](Padding.lean) · [Finite](Finite.lean) |
| Absorb the additive constants and combine the bounds | [LowerBound](LowerBound.lean) · [Expectation](Expectation.lean) · [Optimal](Optimal.lean) |

The lower bound uses the action of Clifford operations on Pauli observables. The [free and paid operations](Operations.lean) allow a larger class of histories than the physical gate set. The [upper bound](Optimal.lean) uses the concrete Hadamard, $T$ and CNOT circuit of [Theorem I.1](../Paper/Linear.lean).

## Four-qubit test

[`Protocol.forced`](Finite.lean) gives a stabilizer input for which the probability of using at least one $T$ gate exceeds $1/624$. Lean checks all 256 Pauli coefficients and the Fourier amplitude using integer arithmetic and bounds on square roots. The [standalone check](../../../checks/check_tcount.py) reproduces these calculations with the Python standard library.

Run `python3 measurement-free/checks/check_tcount.py` from the repository root.
