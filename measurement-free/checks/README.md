# Numerical checks

These scripts test specific steps of the proof on small instances. Some use reduced parameter sizes or simpler codes so that we can enumerate all inputs. The scripts do not generate the full circuit or establish its asymptotic bounds.

From the measurement-free directory, use Python 3.10 or later with NumPy. We tested the scripts with Python 3.12.14 and NumPy 2.3.5.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install numpy
.venv/bin/python checks/run_all.py
```

The runner prints the numerical discrepancies and stops on the first failure. A successful run ends with `All 9 checks passed.` To run one check, use its path, for example `.venv/bin/python checks/check_blocks.py`. Run individual scripts with Python assertions enabled.

## Where each check enters the [paper](../paper/measurement-free-qft.pdf)

| Script | What it checks | Section |
| --- | --- | --- |
| [Blocks](check_blocks.py) | Overlapping transforms, unequal final blocks, padding and the error budget | Sections III and V, Appendix B |
| [Overlap](check_overlap.py) | Entrywise projection, trace overlap, omitted phases and inverse normalization | Section IV, Appendices C, E, K and M |
| [Signed projection](check_signed_projection.py) | Averaging over shifts, cancellation of characters and the sign of the correction | Section IV, Appendices D and J |
| [Phase splitting](check_phase_splitting.py) | Exact decomposition of a product phase and the polynomial correction for small phases | Appendices D and L |
| [Autocorrelation](check_autocorrelation.py) | Quadratic reduction of the error after correlation and amplification | Appendix D |
| [Decoder](check_decoder.py) | Separation of paths, syndrome recursion and recovery of the error | Appendix F |
| [Spectrum](check_spectrum.py) | Both partial Fourier spectra after masking and the change of modulus | Appendix G |
| [Labels](check_labels.py) | Readout probabilities, coherent erasure and carries in a small repetition code | Appendix I |
| [Four-qubit test](check_tcount.py) | Exact integer checks of the Fourier amplitude and all 256 Pauli coefficients in the expected $T$-count proof | Appendix O |

Two checks also deliberately alter a step. The overlap check drops a projection, and the signed projection check reverses a phase correction. In both cases the script requires the altered expression to disagree with the target.
