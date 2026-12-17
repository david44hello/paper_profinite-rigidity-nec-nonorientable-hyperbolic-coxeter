# What to read

We derive Theorems A and B of the paper in Lean 4 from four inputs that Lean does not prove. Two of them contain results of the paper itself, Corollary 7.1 and Lemma 8.1. The other two inputs combine published theorems with the geometric identifications in the table below. Each input is a named proposition in `Defs/Inputs.lean` and appears as an explicit hypothesis of every theorem that uses it.

The other theorems listed below have no such hypothesis. No theorem uses an axiom other than Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`, and there are no custom axioms. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps the claims of the paper to their theorems, or says why a claim is not formalized.

## The definitions

`Defs/Basic.lean`:

- `SameFiniteQuotients Λ Γ`: a finite group is a quotient of `Λ` if and only if it is a quotient of `Γ`; this is `C(Λ) = C(Γ)`.
- `AbsolutelyProfinitelyRigid Γ`: every finitely generated, residually finite group `Λ` with `C(Λ) = C(Γ)` is isomorphic to `Γ`.
- `HasFiniteAbsoluteGenus Γ`: the finitely generated, residually finite groups `Λ` with `C(Λ) = C(Γ)` fall into finitely many isomorphism classes.

`Defs/Completion.lean`: `Completion G` is Mathlib's profinite completion of `G`, and `toCompletion G` is the canonical map `G → Ĝ`.

`Defs/Signature.lean`:

- `NECSignature`: a signature `(g; ±; [a_1, …, a_u]; {(b_{1,1}, …), …, (b_{k,1}, …)})` as in (8.1), with `IsProper` for the conditions stated there, `chi` for the orbifold Euler characteristic (8.2), and `fuchsian` for the Fuchsian signature of Lemma 8.4.
- `NECGroup σ`: the group with Macbeath's presentation for the signature `σ`. In Lean this presentation is the definition. That these groups, for proper signatures with negative Euler characteristic, are up to isomorphism exactly the proper cocompact hyperbolic NEC groups is the theorem of Macbeath, which is not formalized.
- The groups of Theorem B, by their presentations: `NonorientableSurfaceGroup k` (generators `d_1, …, d_k`, relation `d_1² ⋯ d_k² = 1`), `KleinBottleGroup`, `TriangleReflectionGroup p q r` and `RightAngledPolygonGroup m`.

`Defs/Surface.lean`:

- `SurfaceGroup g`: the group `⟨a_i, b_i | ∏ a_i b_i a_i⁻¹ b_i⁻¹⟩` of the closed orientable surface of genus `g`.
- `intersectionForm u v`: the intersection number `∑ (u(a_i) v(b_i) - u(b_i) v(a_i))` of two homomorphisms to `ℤ/3`.
- `ReversesOrientation α`: the automorphism `α` multiplies the intersection form by `-1`. For `g ≥ 2`, the only genera used here, and an automorphism that comes from a homeomorphism, this says that the homeomorphism reverses the orientation.
- `NECSignature.sign σ`: the orientation character `NECGroup σ → {1, -1}`. Its kernel is the orientation-preserving subgroup `Γ⁺`.

## The four inputs

| Name in Lean | What it says | Source |
| --- | --- | --- |
| `SurfaceGroupsRigid` (`h71`) | For `g ≥ 2`, `π_1(Σ_g)` is absolutely profinitely rigid. | Corollary 7.1 of the paper (Part I). |
| `SurfaceSubgroupInput` (`hS`) | A proper cocompact hyperbolic NEC group `Γ` has a normal subgroup `S ≅ π_1(Σ_g)` of finite index, `g ≥ 2`. Elements that act trivially on `H¹(S; ℤ/3)` lie in `S`. Conjugation by `x` reverses the orientation of `S` exactly when the orientation character of `x` is `-1`. | Selberg's lemma for the existence of `S`; Lemma 8.1 of the paper for the action on homology; the action of a surface homeomorphism on signed intersection numbers for the last part. |
| `RealizationInput` (`hR`) | A finite group that acts faithfully by outer automorphisms on `π_1(Σ_g)`, `g ≥ 2`, not only by orientation-preserving ones, is the quotient of a proper cocompact hyperbolic NEC group by a normal subgroup `π_1(Σ_g)`, with the same outer action and the same orientation behaviour. | [FM12, Theorem 8.1] and [Ker83, Theorem 5], which covers orientation-reversing classes; the lifts of the isometries to the universal cover; and the presentations of [Mac67]. |
| `FuchsianInput` (`hF`) | If the orientation-preserving subgroups of two proper cocompact hyperbolic NEC groups have the same finite quotients, then they are isomorphic and have the same Fuchsian signature. | [BCR16, Theorem 1.1]; Lemma 8.4, see [Sin74, Theorem 2]; and the classification of cocompact Fuchsian groups. |

## Proved from the four inputs

- **Theorem A(1), (2)**, which is Proposition 8.3 (`thm_A_1_2`). Let `φ` be an isomorphism from the profinite completion of a finitely generated, residually finite group `Λ` to that of `Γ = NECGroup σ`, with `σ` proper and `χ(σ) < 0`. Then `Λ ≅ NECGroup σ'` with `σ'` proper and `χ(σ') = χ(σ)`; the abelianizations are isomorphic; `φ` maps the closure of `Λ⁺` onto the closure of `Γ⁺`; and `Λ⁺ ≅ Γ⁺`. The identification of `Λ` with `NECGroup σ'` may depend on `φ`.
- **Theorem A(3)** (`thm_A_3`): the absolute profinite genus of `Γ` is finite.
- **Theorem B(1)** (`thm_B_1`): `π_1(N_k)` is absolutely profinitely rigid for every `k ≥ 1`. The inputs are used only for `k ≥ 3`.
- **Theorem B(2)** (`thm_B_2`): `Δ*(p, q, r)` is absolutely profinitely rigid when `p, q, r ≥ 2` and `1/p + 1/q + 1/r < 1`.
- **Theorem B(3)** (`thm_B_3`): the right-angled `m`-gon group is absolutely profinitely rigid for `m ≥ 5`.

## Proved with no such input

- **Theorem B(1) for `k = 1, 2`** (`thm_B_1_projective_plane`, `thm_B_1_klein_bottle`).
- **Section 1** (`sec_1_completion`): two finitely generated groups have the same finite quotients if and only if their profinite completions are isomorphic as topological groups [BCR16, Theorem 2.5].
- **Lemma 8.2** (`lemma_8_2`): two extensions of `Q` by a group with trivial center that induce the same outer action are isomorphic, by an isomorphism that is the identity on the subgroup and on `Q`. Closed orientable surface groups of genus at least 2 have trivial center (`prop_8_3_center`).
- **Lemma 8.1, two steps of the proof:** the kernel of `GL_d(ℤ) → GL_d(ℤ/3)` is torsion-free (`minkowski_mod_three`); and over `ℤ/3` a linear map that multiplies a nonzero bilinear pairing by `-1` is not the identity (`lemma_8_1_reversing`).
- **Lemma 8.4, the computation:** with the cone orders of Lemma 8.4(2), the identity `χ(Λ⁺) = 2χ(Λ)` is equivalent to `g_+ + 1 = αg + k` (`lemma_8_4_genus`); it holds for the signature of the lemma (`lemma_8_4_chi`); and `r = 2u + ∑ s_j` (`lemma_8_4_card`). That the orientation-preserving subgroup has this signature is geometric and is not formalized.
- **Proposition 8.3(3), last step** (`prop_8_3_abelianization`): finitely generated groups with the same finite quotients have isomorphic abelianizations.
- **Theorem A(3), the count** (`thm_A_3_signatures`): only finitely many proper NEC signatures have a given Fuchsian signature.
- **Section 9:** the signatures of the three families present the groups of Theorem B (`sec_9_1_presentation`, `sec_9_2_presentation` for the corner orders in any order, `sec_9_3_presentation`), and the two presentations of the Klein bottle group agree (`sec_9_1_klein_presentation`); every involution of `GL_2(ℤ)` with eigenvalues `1` and `-1` is conjugate to `diag(1, -1)` or to the exchange of the two coordinates (`sec_9_1_involutions`); for `k ≥ 3`, a proper signature with Fuchsian signature `(k - 1; [])` whose group has the finite quotients of `π_1(N_k)` is `(k; -; []; {})` (`sec_9_1_signature`); and the abelianizations (`sec_9_2_exponent`, `sec_9_2_abelianization`, `sec_9_3_abelianization`, `sec_9_3_case_1`, `sec_9_3_case_2`).

## Not formalized

Part I, that is, Theorem 2.1, Lemmas 3.1 to 6.2, Corollary 6.3 and Corollary 7.1; Lemma 8.1 itself; the geometric content of Lemma 8.4; and the classification of NEC groups by their signatures. We do not formalize hyperbolic orbifolds, mapping class groups, Nielsen realization, Novikov rings or `L²`-Betti numbers here.

## Where a Lean proof takes another route

- **Proposition 8.3, the orientation.** The paper reads the orientation character from the action on `H²(S; ℤ/3)` and uses that surface groups are good in the sense of Serre. Lean uses the Heisenberg group of order 27. Two homomorphisms `u, v : π_1(Σ_g) → ℤ/3` are the two coordinates of one homomorphism to the Heisenberg group exactly when their intersection number is 0. For one finite quotient `q : Γ → D`, every homomorphism from `S` to the Heisenberg group factors through `S → q(S)`. Counting homomorphisms gives the same factorization through `q(S)` for the corresponding subgroup of `Λ`. The two intersection forms on characters of `q(S)` then have the same zero pairs, so they differ by a nonzero scalar. This scalar cancels in the test for orientation reversal.
- **Proposition 8.3, the subgroups.** For a finite quotient `q : Γ → D`, the isomorphism `φ` gives a surjection `p : Λ → D` such that for every subgroup `B` of `D` the closures of `p⁻¹(B)` and `q⁻¹(B)` correspond under `φ`, and these two subgroups have the same finite quotients. This takes the place of [BCR16, Corollaries 2.8 and 2.9].
- **Section 1.** The proof does not use the subgroups that are intersections of all normal subgroups of bounded index. Compactness gives continuous surjections between the completions in both directions, and a continuous surjective endomorphism of the completion of a finitely generated group is injective.
- **Theorem B(1), `k = 2`.** The paper uses that the completion is torsion-free [BCR16, Corollary 2.16]. Lean works with finite cyclic and dihedral quotients.
- **Theorem B(1), `k ≥ 3`.** In place of the torsion-free completion, Lean uses `k` homomorphisms from `π_1(N_k)` to the quaternion group of order 8. Transferring their joint image to the competing group and projecting to `C_2` gives `k` independent characters that vanish on all involutions. Their products give `2^k` distinct characters. With Fuchsian signature `(k - 1; [])`, a mirror boundary would leave at most `k - 1` free binary choices, since reflections map to the identity and the long relation determines one connecting generator.
- **Closed orientable surface groups of genus at least 2 have trivial center.** Lean splits the group as an amalgam of two free groups over an infinite cyclic group.

## Comparing the statements

[../comparator/Challenge.lean](../comparator/Challenge.lean) repeats the statements of `Paper/Statements.lean` with their proofs left open. See [../comparator/README.md](../comparator/README.md).

## How this release was checked

We ran `bash scripts/check.sh` in a fresh checkout with Lean 4.35.0, the pinned Mathlib dependencies and no previous build of this project. All 28 declarations matched the axiom reports in [AUDIT.md](AUDIT.md). Only Lean’s three standard axioms appeared. Five declarations take the four explicit hypotheses listed above.

`lake comparator` accepted all 28 statements in both standard and `--paranoid` modes with NanoDa 0.4.32. The second run used the same statement and solution exports as the first.

`leanchecker` replayed all 26 library modules containing declarations. The remaining module only imports others. A separate export covered all 775 distinct safe declaration names in the library. All seven checks of this export passed, using Lean’s default and paranoid kernels, Lean4Lean, con-leche, con-ron, the bundled NanoDa and NanoDa 0.4.32. The two NanoDa runs use different versions of the same checker. Both reported zero type-checking errors and a warning about printing the axioms.
