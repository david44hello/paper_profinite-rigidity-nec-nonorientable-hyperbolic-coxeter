# Finite Quotients Determine Every Cocompact Hyperbolic Triangle Reflection Group

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/DLGMM.KJVQZ  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25570608  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25341101  
**Hexagon:** https://hexagonmath.org/2612.04108  

## Summary

A cocompact non-Euclidean crystallographic (NEC) group is a discrete cocompact group of isometries of the hyperbolic plane that contains orientation-reversing elements. Let Γ be such a group, and let Λ be any finitely generated, residually finite group with the same finite quotients as Γ; we assume nothing else about Λ. We prove that Λ is isomorphic to a cocompact NEC group with the same orbifold Euler characteristic and the same abelianization as Γ. Every isomorphism between the profinite completions of Λ and Γ matches the closures of their orientation-preserving subgroups of index 2, and these two Fuchsian subgroups are isomorphic. It follows that only finitely many groups Λ occur up to isomorphism: every cocompact NEC group has finite absolute profinite genus. We then prove that Λ ≅ Γ for three infinite families: all cocompact hyperbolic triangle reflection groups Δ*(p,q,r), arithmetic or not; all compact right-angled hyperbolic m-gon reflection groups (m ≥ 5); and all closed non-orientable surface groups. Among triangle reflection groups this was previously known for fourteen arithmetic examples, by work of Bridson, McReynolds, Reid and Spitler, while some higher-dimensional right-angled Coxeter groups have infinite absolute profinite genus. Closed surface groups, orientable or not, are also treated in a companion paper. Our proof first establishes, as there, absolute profinite rigidity of closed orientable surface groups of genus at least two through a structure theorem at a single prime. It then carries rigidity across finite extensions: cohomology with ℤ/3ℤ coefficients shows that the finite quotient acts faithfully by mapping classes and detects which of them reverse orientation, and Kerckhoff's Nielsen realization theorem for the extended mapping class group then realizes Λ as an NEC group.

## Repository Contents

- `paper/profinite_rigidity_nec_nonorientable_hyperbolic_coxeter_v2.pdf` — Frozen `v2` manuscript PDF (15 pages).
- `paper/profinite_rigidity_nec_nonorientable_hyperbolic_coxeter_v2.tex` — Public LaTeX source for `v2`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v1`](https://github.com/david44hello/paper_profinite-rigidity-nec-nonorientable-hyperbolic-coxeter/tree/v1/lean), Apache License 2.0).
- Earlier release: tag [`v1`](https://github.com/david44hello/paper_profinite-rigidity-nec-nonorientable-hyperbolic-coxeter/tree/v1).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_profinite-rigidity-nec-nonorientable-hyperbolic-coxeter/tree/v1/lean (checked with `lake comparator` using `nanoda` 0.4.32). 23 of 28 checked statements are proved unconditionally (the profinite-completion equivalence of Section 1, the projective-plane and Klein-bottle cases of Theorem B part 1, the mod-3 sign contradiction and Minkowski torsion-freeness steps behind Lemma 8.1, centerless extension uniqueness of Lemma 8.2, trivial center and abelianization steps of Proposition 8.3, the Euler-characteristic, genus, and cone-count computations behind Lemma 8.4, signature finiteness in Theorem A part 3, and the presentations, involution conjugacy, signature recovery, and abelianizations of Section 9), and 5 (Theorem A parts 1–2 and Proposition 8.3, Theorem A part 3, and Theorem B parts 1–3) are proved from unformalized results of this paper including Corollary 7.1, Lemma 8.1, and Lemma 8.4 together with cited results including Selberg's lemma from Selberg, 1960, Nielsen realization from Kerckhoff, 1983, Theorem 5 with presentations of Macbeath, 1967, and Fuchsian rigidity from Bridson, Conder, and Reid, 2016, Theorem 1.1, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Full Theorems A and B, Part I covering Theorem 2.1, Lemmas 3.1–6.2, Corollary 6.3, and Corollary 7.1, Lemmas 8.1 and 8.4, mapping class groups, and the Macbeath–Singerman classification of NEC groups are not formalized as stated.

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

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 15:30:42 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981322** (`2026-12-23 15:39:55 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
