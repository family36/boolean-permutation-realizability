# Lean supplement: the unrestricted reduction

[**Final.lean**](Final.lean) contains `NRed.Instance.end_to_end`. For an explicitly given Boolean circuit with three existential function outputs and their dependency masks, Lean verifies an executable construction of a square Boolean matrix and proves:

- The three-function dependency-quantified instance is satisfiable if and only if a Boolean permutation realizes exactly the constructed matrix's essential dependencies.
- If the circuit has `u` universal inputs and `m` gates, the number of matrix entries is at most `(8(u+m)+32)^16`.

The construction does not require nonempty or disjoint masks for its correctness. `NRed.Instance.transfer` states explicitly how to compose it with an upstream language reduction with the required three disjoint nonempty dependency sets, a satisfiability equivalence, and an upstream size bound. The upstream NEXP-completeness result is [Fung–Tan, SAT 2023, Theorem 5](https://doi.org/10.4230/LIPIcs.SAT.2023.10).

## Scope

This supplement formalizes a simplified reduction for the **unrestricted** realizability problem. It does not formalize the paper's sparse strengthening or preserve its row/column weight and strict Hall restrictions. The upstream completeness theorem, the machine-model polynomial-time bound, and the NEXP membership argument are not Lean theorems here. The paper's PDF is unchanged from the initial publication.

## Reproduce

Use Lean 4.36.0, Mathlib v4.36.0 at the revision pinned by the [parent Lake manifest](../lake-manifest.json), and Python 3.10 or later. From the repository root:

    cd formal
    lake exe cache get
    python -I -B reduction/run.py --fresh Final Smoke

With an existing compatible Mathlib checkout, set `NRED_FORMAL` to that Lake project instead. The runner checks one module at a time and does not materialize the full output matrix. The [replay log](replay.log) records a clean build of 29 modules, including both final theorems and the smoke tests. Only `propext`, `Classical.choice`, and `Quot.sound` occur in the recorded theorem dependencies. [Source notes](SourceNotes.md) describe the encoding in Japanese.

The construction has polynomial output size but is not intended as a practical algorithm. Do not try to materialize the dense output matrix for the smoke-test inputs; the tests query individual entries.
