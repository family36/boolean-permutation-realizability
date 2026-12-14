# Lean verification

The source [Wire.lean](Wire.lean) uses Boolean triples and independently chosen base points. Physical copies of a logical symbol are required to have equal differences, not equal values. `Ok` means a difference preserves the output at **some** base point. The local results are:

- `Wire.transmission`: a five-row block satisfying the local no-collision hypothesis can pass or cut a difference.
- `Wire.selector`: under local stability, a four-row selector can transmit on at least one of its two channels.
- `Wire.controlled`: after fixing controls, one of the two branches of a three-row switch transmits. The only required rigidity is that changing its state cannot be hidden with both branch inputs unchanged.
- `Wire.forced`: if every possible branch is prescribed by a nonconstant Boolean function of the controls, then a local first difference equals that function.

These four local results alone do **not** constitute a Lean formalization of the complexity classifications. A separate [supplement](reduction/README.md) now verifies a simplified unrestricted reduction end to end, with a polynomial output-size bound. The sparse strengthening and formal complexity-class and machine-time arguments remain outside that verification.

## Reproduce

The package pins Lean 4.36.0 and Mathlib v4.36.0. The [manifest](lake-manifest.json) records the exact dependencies. With Lean and Lake installed via elan, and Python 3.10 or later, run from this directory:

    lake exe cache get
    python -I -B -X utf8 check.py

The first command requires network access and space for Mathlib if dependencies are not already cached. Alternatively, `python -I -B -X utf8 check.py /path/to/compatible/lake/project` uses an existing project with this toolchain and Mathlib revision. This second mode was used for the [recorded check](checks.txt). The proof sources are always taken from this directory. The script checks one file at a time with one Lean thread, a memory limit and a per-file timeout. On a slower system a timeout means the check is incomplete, not that a theorem was rejected.

The record includes SHA-256 digests and the declarations inspected with `#print axioms`. The only dependencies reported are `propext`, `Classical.choice` and `Quot.sound`.
