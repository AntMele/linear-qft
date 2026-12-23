# Optimal Approximate Quantum Fourier Transform

**Antonio Anna Mele, Jens Eisert and Lennart Bittel** · [Hexagon 2612.05861v2](https://hexagonmath.org/2612.05861v2) · December 22, 2026

| File | Original on Hexagon |
| --- | --- |
| [Paper, 25 pages](optimal-qft.pdf) | [Versioned PDF](https://hexagonmath.org/pdf/2612.05861v2) |
| [LaTeX source](main.tex) | [Source archive](https://hexagonmath.org/src/2612.05861v2) |
| [BibTeX citation](citation.bib) | [BibTeX download](https://hexagonmath.org/api/bibtex/2612.05861v2) |

The paper is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The files above are unchanged. The source includes the figures and bibliography.

## Build locally

With TeX Live, run the following from this directory.

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build main.tex
```

The local build goes to `build/main.pdf`. Its date follows the day of compilation. Hexagon adds its own version stamp to the deposited PDF.

[Results and formal verification](../) · [Lean proof guide](../lean/) · [Numerical checks](../checks/)
