# Small executable checks

These are illustrations, not an exhaustive proof of the reductions. Both programs use only Python 3.10 or later and its standard library, require assertions, and enforce a short time budget. Run one at a time from this directory:

    python -I -B -X utf8 nexp_check.py
    python -I -B -X utf8 subcubic_check.py

## Three switches

[Program](nexp_check.py) · [recorded output](nexp_check.txt).

The local test takes every pair of balanced, fully dependent three-input functions and every two-input slice of a switch row. Among 53,824 triples, 2,640 satisfy the weaker rigidity hypothesis of `Wire.controlled`; 464 satisfy the stronger local injectivity condition. The transmission implication holds in each case.

The end-to-end test uses a hand-specified counterexample formula with three universal bits, three function values and no gate auxiliaries. It tests two choices of functions on the **same** 1,425-coordinate physical matrix. For each choice it checks all 4,096 control words against the cycle condition, including a nontrivial input polarity and constant functions. It constructs a collision of full input words for each of the eight failing controls of one choice and checks five sampled full-word decodings per choice.

## Subcubic example

[Program](subcubic_check.py) · [recorded output](subcubic_check.txt).

The formula is `(x or y) and (not x or not y) and y`. The matrix has 623 coordinates. Both choices of the existential bit are tested over all 32 control words. There is one explicit collision for the wrong choice, with one sample decoding per other control word.

Neither program searches over all possible functions on its full matrix, enumerates all full input words, or implements a general circuit-to-matrix compiler. A collision for one choice of functions does not imply that its matrix is unrealizable.
