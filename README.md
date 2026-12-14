# The complexity of realizing Boolean permutations with prescribed dependencies

**Keita Yamamoto** · [Paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [References](paper/refs.bib)

## Question

Draw an arrow from input bit `j` to output bit `i` if flipping `j` can change output `i` for at least one input. Given only the pattern of arrows, is there a reversible operation on bit strings with **exactly** that pattern? The input here is an explicit square binary matrix, not a circuit or a list of candidate functions.

## Results in the manuscript

- **General case.** The existence problem is NEXP-complete. The reduction needs only three rows of weight greater than three, with disjoint supports. Every other row has weight two or three, every column has weight two to four, and strict Hall holds. Two long rows suffice for PSPACE-hardness.
- **Small supports.** With all row and column weights two or three, the problem is already complete for the second existential level of the polynomial hierarchy. With disjoint ternary supports it is NP-complete. The paper states the additional restrictions precisely and treats verification of *given* tables separately.
- **Forced functions.** Some realizable matrices of order linear in `k` have a single long row of weight `2k + 2` for which every realization needs degree `2k + 1` and at least `2^(k+1) − 1` algebraic-normal-form monomials. Both minima are attained. This is not a lower bound for general circuits.

The main classification concerns worst-case complexity. It does not rule out useful structural characterizations or fast algorithms on other restricted families.

## Verification and limitations

This is a **research preprint for review**. The global reductions and complexity statements are mathematical arguments in the manuscript, not machine-checked theorems. The [Lean development](formal/README.md) verifies four local results about transmitting input differences and forcing a derivative. The [two small executable checks](code/README.md) test local statements and examples, not all instances.

This work concerns the same realizability question studied in [Exact interaction graphs of bijective Boolean networks over F₂](https://github.com/family36/dependency-matrices). The older work is not a release of this manuscript.

**Lean supplement (14 December 2026):** The [end-to-end reduction](formal/reduction/README.md) now verifies a simplified, unrestricted reduction in both directions and its polynomial output-size bound. It does not formalize the published sparse strengthening or the machine-model complexity arguments. The original PDF remains unchanged.

## AI use and review

OpenAI `gpt-6.3-astra` agents contributed to mathematical exploration, literature search, proof development, formal verification, manuscript preparation and review. Separate agents checked the arguments and statements. These checks are not external peer review. No line-by-line human verification or claim of priority is implied.

## Reproduction and citation

- From `paper/`, run `latexmk -pdf main.tex` with a standard TeX Live installation, or run pdfLaTeX, BibTeX, then pdfLaTeX twice.
- [Formal verification instructions](formal/README.md) · [recorded checks](formal/checks.txt)
- [SHA-256 manifest](SHA256SUMS): run `sha256sum -c SHA256SUMS` from the repository root to check the supplied files before rebuilding.
- [Citation metadata](CITATION.cff) · [License](LICENSE). Code: MIT. Manuscript, records and documentation: CC BY 4.0.
