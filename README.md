# Finite Quotients Determine Every Cocompact Hyperbolic Triangle Reflection Group

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript ([`paper/profinite_rigidity_nec_nonorientable_hyperbolic_coxeter_v1.pdf`](paper/profinite_rigidity_nec_nonorientable_hyperbolic_coxeter_v1.pdf), `v1`), public LaTeX source ([`paper/profinite_rigidity_nec_nonorientable_hyperbolic_coxeter.tex`](paper/profinite_rigidity_nec_nonorientable_hyperbolic_coxeter.tex)), and Lean 4 formalization companion (`lean/` and `comparator/`) for *Finite Quotients Determine Every Cocompact Hyperbolic Triangle Reflection Group*.

## Summary

A cocompact non-Euclidean crystallographic (NEC) group is a discrete cocompact group of isometries of the hyperbolic plane that contains orientation-reversing elements. Let `Γ` be such a group, and let `Λ` be any finitely generated, residually finite group with the same finite quotients as `Γ`; we assume nothing else about `Λ`. We prove that `Λ` is isomorphic to a cocompact NEC group with the same orbifold Euler characteristic and the same abelianization as `Γ`. Every isomorphism between the profinite completions of `Λ` and `Γ` matches the closures of their orientation-preserving subgroups of index `2`, and these two Fuchsian subgroups are isomorphic. It follows that only finitely many groups `Λ` occur up to isomorphism: every cocompact NEC group has finite absolute profinite genus. We then prove that `Λ ≅ Γ` for three infinite families: all cocompact hyperbolic triangle reflection groups `Δ*(p, q, r)`, arithmetic or not; all compact right-angled hyperbolic `m`-gon reflection groups (`m ≥ 5`); and all closed non-orientable surface groups. Among triangle reflection groups this was previously known for fourteen arithmetic examples, by work of Bridson, McReynolds, Reid and Spitler, while some higher-dimensional right-angled Coxeter groups have infinite absolute profinite genus. Closed surface groups, orientable or not, are also treated in a companion paper. Our proof first establishes, as there, absolute profinite rigidity of closed orientable surface groups of genus at least two through a structure theorem at a single prime. It then carries rigidity across finite extensions: cohomology with `ℤ/3ℤ` coefficients shows that the finite quotient acts faithfully by mapping classes and detects which of them reverse orientation, and Kerckhoff's Nielsen realization theorem for the extended mapping class group then realizes `Λ` as an NEC group. The deduction of the main results from surface-group rigidity and the other stated inputs is verified in Lean.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/profinite_rigidity_nec_nonorientable_hyperbolic_coxeter_v1.pdf` | Frozen `v1` manuscript PDF (15 pages) |
| `paper/profinite_rigidity_nec_nonorientable_hyperbolic_coxeter.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`28` distinct mapped declarations across `29` mapped rows in `28` `.lean` files, `0` custom axioms, `0` cited axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`28` distinct mapped declarations across `29` mapped rows of `34` total rows: `23` unconditional + `5` conditional [`6` map rows], `0` custom axioms, `0` cited axioms; Part I — Sections `2–7`, including Theorem `2.1` and Corollary `7.1` — and Lemma `8.1` remain outside the formalization):** Theorems A and B are derived in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) from four explicit hypotheses that remain outside the formalization — the paper's own Corollary `7.1` (absolute profinite rigidity of closed orientable surface groups of genus at least `2`), Selberg's lemma together with the paper's own Lemma `8.1`, Kerckhoff's Nielsen realization theorem with Macbeath's presentations, and the Bridson–Conder–Reid theorem with the signatures of Fuchsian groups. The proofs were checked with `lake comparator` using `nanoda 0.4.32`. Unconditional (`23` rows, using Lean's three standard axioms with no further hypotheses) formalizations cover Theorem B(1) for the projective plane (`k = 1`) and the Klein bottle (`k = 2`), Lemma `8.2`, the algebraic steps of Lemmas `8.1` and `8.4`, the signature count of Theorem A(3), the presentations, `GL_2(ℤ)` involutions, abelianizations, and `k ≥ 3` signature step of Section `9`, and the criterion that finitely generated groups have the same finite quotients if and only if their profinite completions are isomorphic. Five rows (Part I Sections `2–7`, Lemma `8.1` itself, the geometric content of Lemma `8.4`, and Macbeath's classification) are not formalized. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
