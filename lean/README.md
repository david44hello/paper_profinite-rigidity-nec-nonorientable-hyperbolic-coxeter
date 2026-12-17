# Lean proofs: profinite rigidity of cocompact NEC groups

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_profinite-rigidity-nec-nonorientable-hyperbolic-coxeter).

We derive Theorems A and B in Lean 4 from four inputs, which are explicit hypotheses of the theorems and are not proved in Lean:

1. **Corollary 7.1** of the paper: closed orientable surface groups of genus at least 2 are absolutely profinitely rigid.
2. **Selberg's lemma with Lemma 8.1** of the paper: a cocompact NEC group has a normal surface subgroup of finite index whose quotient acts faithfully on homology modulo 3.
3. **Nielsen realization** [Ker83, Theorem 5], with the presentations of Macbeath.
4. **The theorem of Bridson, Conder and Reid** [BCR16, Theorem 1.1], with the signatures of Fuchsian groups.

Given these inputs, Lean proves:

- **Theorem A:** a finitely generated, residually finite group `Λ` whose profinite completion is isomorphic to that of a proper cocompact hyperbolic NEC group `Γ` is itself such a group, with the same orbifold Euler characteristic and the same abelianization; the given isomorphism matches the closures of the orientation-preserving subgroups, and `Λ⁺ ≅ Γ⁺`; and the absolute profinite genus of `Γ` is finite.
- **Theorem B:** the groups of all closed non-orientable surfaces, all hyperbolic triangle reflection groups, and all compact right-angled hyperbolic polygon groups with at least 5 sides are absolutely profinitely rigid.

With no such hypothesis, Lean proves Theorem B for the projective plane and the Klein bottle, Lemma 8.2, the algebraic steps of Lemmas 8.1 and 8.4, the presentations and abelianizations of Section 9, and the equivalence of "the same finite quotients" with "isomorphic profinite completions" for finitely generated groups.

What is proved, what is taken as given, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 28 distinct declarations across 29 mapped rows (5 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
