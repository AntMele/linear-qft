# Numerical checks

These scripts test specific steps of the proof on small instances. Some use reduced parameter sizes or simpler codes so that we can enumerate all inputs. The scripts do not generate the full circuit or establish its asymptotic bounds.

From the measurement-free directory, use Python 3.10 or later with NumPy. We tested the scripts with Python 3.12.14 and NumPy 2.3.5.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install numpy
.venv/bin/python checks/run_all.py
```

The runner prints the numerical discrepancies and stops on the first failure. A successful run ends with `All 8 checks passed.` To run one check, use its path, for example `.venv/bin/python checks/check_blocks.py`. Run individual scripts with Python assertions enabled.

## Where each check enters the [paper](../paper/measurement-free-qft.pdf)

| Script | What it checks | Section |
| --- | --- | --- |
| [Blocks](check_blocks.py) | Overlapping transforms, unequal final blocks, padding and the error budget | VII, XI |
| [Overlap](check_overlap.py) | Entrywise projection, trace overlap and the polynomial approximation to its inverse | VIII, X, Appendix H |
| [Signed projection](check_signed_projection.py) | Averaging over shifts, cancellation of characters and the sign of the correction | VIII, IX, Appendix E |
| [Phase splitting](check_phase_splitting.py) | Exact decomposition of a product phase and the polynomial correction for small phases | IX, Appendix G |
| [Autocorrelation](check_autocorrelation.py) | Quadratic reduction of the error after correlation and amplification | IX |
| [Decoder](check_decoder.py) | Separation of paths, syndrome recursion and recovery of the error | Appendix A |
| [Spectrum](check_spectrum.py) | Both partial Fourier spectra after masking and the change of modulus | Appendix B |
| [Labels](check_labels.py) | Readout probabilities, coherent erasure and carries in a small repetition code | Appendix D |

Two checks also deliberately alter a step. The overlap check drops a projection, and the signed projection check reverses a phase correction. In both cases the script requires the altered expression to disagree with the target.
