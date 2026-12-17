-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
public import NECRigidity.Defs.Basic
public import NECRigidity.Defs.Completion
public import NECRigidity.Defs.Inputs
public import NECRigidity.Defs.Signature
public import NECRigidity.Defs.Surface
public import NECRigidity.Proofs.Abelianizations
public import NECRigidity.Proofs.Extension
public import NECRigidity.Proofs.Involution
public import NECRigidity.Proofs.LowGenus
public import NECRigidity.Proofs.Minkowski
public import NECRigidity.Proofs.Presentations
public import NECRigidity.Proofs.Abelian
public import NECRigidity.Proofs.Completion
public import NECRigidity.Proofs.Signature
public import NECRigidity.Proofs.SurfaceSignature
public import NECRigidity.Proofs.TheoremA
public import NECRigidity.Proofs.TheoremB
public import NECRigidity.Proofs.Center

/-!
# The formalized results

Each theorem states one result or one displayed step of the paper, named by its number there.
`C(Λ) = C(Γ)` is `SameFiniteQuotients Λ Γ`. `NECGroup σ` is the group with Macbeath's presentation
for the signature `σ`. Theorems A and B are proved given four inputs that are not proved here, and that
are stated in `Defs/Inputs.lean`: `h71` is Corollary 7.1 of the paper; `hS` is Selberg's lemma with
Lemma 8.1 of the paper; `hR` is Nielsen realization with Macbeath's presentations; `hF` is a theorem
of Bridson, Conder and Reid with the signatures of Fuchsian groups.
-/

@[expose] public section

namespace NECRigidity

/-! ## Section 1: finite quotients and profinite completions -/

/-- Section 1, [BCR16, Theorem 2.5]: two finitely generated groups have the same finite quotients if
and only if their profinite completions are isomorphic as topological groups. -/
theorem sec_1_completion (Λ Γ : Type) [Group Λ] [Group Γ] (hΛ : Group.FG Λ) (hΓ : Group.FG Γ) :
    SameFiniteQuotients Λ Γ ↔
      Nonempty (Completion Λ ≃ₜ* Completion Γ) :=
  sec_1_completion_proof Λ Γ hΛ hΓ

/-! ## Section 8: extensions, congruence kernels, signatures -/

/-- Lemma 8.2 (centerless extension uniqueness). Let `S` have trivial center, and let
`1 → S → E₁ → Q → 1` and `1 → S → E₂ → Q → 1` be exact sequences that induce the same outer action:
if `e₁` and `e₂` have the same image in `Q`, then their conjugation actions on `S` differ by an inner
automorphism of `S`. Then `E₁ ≅ E₂`, by an isomorphism that is the identity on `S` and on `Q`. -/
theorem lemma_8_2 {S Q E₁ E₂ : Type*} [Group S] [Group Q] [Group E₁] [Group E₂]
    (hS : Subgroup.center S = ⊥)
    (i₁ : S →* E₁) (p₁ : E₁ →* Q) (hi₁ : Function.Injective i₁) (hp₁ : Function.Surjective p₁)
    (h₁ : i₁.range = p₁.ker)
    (i₂ : S →* E₂) (p₂ : E₂ →* Q) (hi₂ : Function.Injective i₂) (hp₂ : Function.Surjective p₂)
    (h₂ : i₂.range = p₂.ker)
    (hout : ∀ (e₁ : E₁) (e₂ : E₂), p₁ e₁ = p₂ e₂ → ∃ s : S, ∀ x y : S,
      i₁ y = e₁ * i₁ x * e₁⁻¹ → i₂ (s * y * s⁻¹) = e₂ * i₂ x * e₂⁻¹) :
    ∃ e : E₁ ≃* E₂, (∀ x, e (i₁ x) = i₂ x) ∧ ∀ y, p₂ (e y) = p₁ y :=
  lemma_8_2_proof hS i₁ p₁ hi₁ hp₁ h₁ i₂ p₂ hi₂ hp₂ h₂ hout

/-- Minkowski's theorem, in the proof of Lemma 8.1: the kernel of `GL_d(ℤ) → GL_d(ℤ/3ℤ)` is
torsion-free. -/
theorem minkowski_mod_three (d : ℕ) (A : Matrix.GeneralLinearGroup (Fin d) ℤ)
    (hA : IsOfFinOrder A)
    (h3 : Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 3)) A = 1) : A = 1 :=
  minkowski_mod_three_proof d A hA h3

/-- Lemma 8.1, orientation-reversing step, linear algebra: over `ℤ/3ℤ`, a linear map that multiplies
a nonzero bilinear pairing by `-1` is not the identity. In the paper the pairing is the cup product
on `H¹(Σ_g; ℤ/3ℤ)`, and the map is induced by an orientation-reversing mapping class. -/
theorem lemma_8_1_reversing {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    (B : V →ₗ[ZMod 3] V →ₗ[ZMod 3] ZMod 3) (hB : B ≠ 0) (f : V →ₗ[ZMod 3] V)
    (hf : ∀ x y, B (f x) (f y) = -B x y) : f ≠ LinearMap.id :=
  lemma_8_1_reversing_proof B hB f hf

/-- Lemma 8.4(1), the computation: with the cone orders of Lemma 8.4(2), the identity
`χ(Λ⁺) = 2 χ(Λ)` holds for the genus `g₊` if and only if `g₊ + 1 = α g + k`. That `Λ⁺` has these cone
orders is geometric and is not formalized. -/
theorem lemma_8_4_genus (σ : NECSignature) (gPlus : ℕ) :
    fuchsianChi (gPlus, σ.fuchsian.2) = 2 * σ.chi ↔
      gPlus + 1 = σ.alpha * σ.genus + σ.cycles.length :=
  lemma_8_4_genus_proof σ gPlus

/-- Lemma 8.4: for a proper signature, the signature of Lemma 8.4 satisfies `χ(Λ⁺) = 2 χ(Λ)`. -/
theorem lemma_8_4_chi (σ : NECSignature) (hσ : σ.IsProper) :
    fuchsianChi σ.fuchsian = 2 * σ.chi :=
  lemma_8_4_chi_proof σ hσ

/-- Lemma 8.4(2), the count: `r = 2u + ∑_j s_j`. -/
theorem lemma_8_4_card (σ : NECSignature) :
    Multiset.card σ.fuchsian.2 = 2 * σ.cone.length + (σ.cycles.map List.length).sum :=
  lemma_8_4_card_proof σ

/-- Proof of Theorem A(3): only finitely many proper NEC signatures have a given Fuchsian signature
`(g_+; [m_1, …, m_r])`. -/
theorem thm_A_3_signatures (s : ℕ × Multiset ℕ) :
    {σ : NECSignature | σ.IsProper ∧ σ.fuchsian = s}.Finite :=
  thm_A_3_signatures_proof s

/-- Proposition 8.3(3), last step: finitely generated groups with the same finite quotients have
isomorphic abelianizations. -/
theorem prop_8_3_abelianization (Λ Γ : Type) [Group Λ] [Group Γ] (hΛ : Group.FG Λ)
    (hΓ : Group.FG Γ) (h : SameFiniteQuotients Λ Γ) :
    Nonempty (Abelianization Λ ≃* Abelianization Γ) :=
  prop_8_3_abelianization_proof Λ Γ hΛ hΓ h

/-- Proof of Proposition 8.3: the fundamental group of a closed orientable surface of genus at least `2`
has trivial center. -/
theorem prop_8_3_center (g : ℕ) (hg : 2 ≤ g) : Subgroup.center (SurfaceGroup g) = ⊥ :=
  prop_8_3_center_proof g hg

/-- Theorem A(1), (2) (Proposition 8.3), given the four inputs. Let `Γ = NECGroup σ` be a proper
cocompact hyperbolic NEC group, and let `φ` be an isomorphism from the profinite completion of a finitely
generated, residually finite group `Λ` to that of `Γ`. Then `Λ` is a proper NEC group with the same
orbifold Euler characteristic (so it is hyperbolic) and the same abelianization; `φ` maps the closure of
`Λ⁺` onto the closure of `Γ⁺`; and `Λ⁺ ≅ Γ⁺`. Here `Γ⁺ = σ.sign.ker` is the orientation-preserving
subgroup. -/
theorem thm_A_1_2 (h71 : SurfaceGroupsRigid) (hS : SurfaceSubgroupInput) (hR : RealizationInput)
    (hF : FuchsianInput) (σ : NECSignature) (hσ : σ.IsProper) (hχ : σ.chi < 0)
    (Λ : Type) [Group Λ] (hfg : Group.FG Λ) (hrf : Group.ResiduallyFinite Λ)
    (φ : Completion Λ ≃ₜ* Completion (NECGroup σ)) :
    ∃ (σ' : NECSignature) (e : Λ ≃* NECGroup σ'), σ'.IsProper ∧ σ'.chi = σ.chi ∧
      Nonempty (Abelianization Λ ≃* Abelianization (NECGroup σ)) ∧
      φ '' closure (toCompletion Λ '' (σ'.sign.ker.comap e.toMonoidHom : Set Λ)) =
        closure (toCompletion (NECGroup σ) '' (σ.sign.ker : Set (NECGroup σ))) ∧
      Nonempty (σ'.sign.ker ≃* σ.sign.ker) :=
  thm_A_1_2_proof h71 hS hR hF σ hσ hχ Λ hfg hrf φ

/-- Theorem A(3), given the four inputs: the absolute profinite genus is finite. -/
theorem thm_A_3 (h71 : SurfaceGroupsRigid) (hS : SurfaceSubgroupInput) (hR : RealizationInput)
    (hF : FuchsianInput) (σ : NECSignature) (hσ : σ.IsProper)
    (hχ : σ.chi < 0) : HasFiniteAbsoluteGenus (NECGroup σ) :=
  thm_A_3_proof h71 hS hR hF σ hσ hχ

/-! ## Section 9.1: closed non-orientable surface groups -/

/-- Section 9.1: the signature `(k; -; []; {})` presents `π_1(N_k)`. -/
theorem sec_9_1_presentation (k : ℕ) :
    Nonempty (NECGroup ⟨k, false, [], []⟩ ≃* NonorientableSurfaceGroup k) :=
  sec_9_1_presentation_proof k

/-- Section 9.1: `π_1(N_2) = ⟨a, b | a b a⁻¹ = b⁻¹⟩`. -/
theorem sec_9_1_klein_presentation :
    Nonempty (KleinBottleGroup ≃* NonorientableSurfaceGroup 2) :=
  sec_9_1_klein_presentation_proof

/-- Section 9.1, case `k = 2`: an involution in `GL_2(ℤ)` that is not the identity and fixes a
nonzero vector is conjugate to `diag(1, -1)` or to the exchange of the two coordinates. -/
theorem sec_9_1_involutions (M : Matrix (Fin 2) (Fin 2) ℤ) (h2 : M * M = 1) (h1 : M ≠ 1)
    (v : Fin 2 → ℤ) (hv : v ≠ 0) (hfix : M.mulVec v = v) :
    ∃ P : Matrix.GeneralLinearGroup (Fin 2) ℤ,
      P.val * M * P⁻¹.val = !![1, 0; 0, -1] ∨ P.val * M * P⁻¹.val = !![0, 1; 1, 0] :=
  sec_9_1_involutions_proof M h2 h1 v hv hfix

/-- Theorem B(1) for `k = 1`: `π_1(ℝP²)` is profinitely rigid in the absolute sense. -/
theorem thm_B_1_projective_plane : AbsolutelyProfinitelyRigid (NonorientableSurfaceGroup 1) :=
  thm_B_1_projective_plane_proof

/-- Theorem B(1) for `k = 2`: the Klein bottle group is profinitely rigid in the absolute sense. -/
theorem thm_B_1_klein_bottle : AbsolutelyProfinitelyRigid KleinBottleGroup :=
  thm_B_1_klein_bottle_proof

/-- Section 9.1, case `k ≥ 3`: a proper signature with the Fuchsian signature `(k - 1; [])`, whose
group has the same finite quotients as `π_1(N_k)`, is `(k; -; []; {})`. -/
theorem sec_9_1_signature (k : ℕ) (hk : 3 ≤ k) (σ : NECSignature) (hσ : σ.IsProper)
    (hf : σ.fuchsian = (k - 1, 0))
    (hq : SameFiniteQuotients (NECGroup σ) (NonorientableSurfaceGroup k)) :
    σ = ⟨k, false, [], []⟩ :=
  sec_9_1_signature_proof k hk σ hσ hf hq

/-- Theorem B(1), given the four inputs: all closed non-orientable surface groups `π_1(N_k)`,
`k ≥ 1`, are profinitely rigid in the absolute sense. -/
theorem thm_B_1 (h71 : SurfaceGroupsRigid) (hS : SurfaceSubgroupInput) (hR : RealizationInput)
    (hF : FuchsianInput) (k : ℕ) (hk : 1 ≤ k) :
    AbsolutelyProfinitelyRigid (NonorientableSurfaceGroup k) :=
  thm_B_1_proof h71 hS hR hF k hk

/-! ## Section 9.2: hyperbolic triangle reflection groups -/

/-- Section 9.2: the signature `(0; +; []; {(b_1, b_2, b_3)})`, where `b_1, b_2, b_3` are `p, q, r`
in any order, presents `Δ*(p, q, r)`. -/
theorem sec_9_2_presentation (p q r : ℕ) (l : List ℕ) (hl : l.Perm [p, q, r]) :
    Nonempty (NECGroup ⟨0, true, [], [l]⟩ ≃* TriangleReflectionGroup p q r) :=
  sec_9_2_presentation_proof p q r l hl

/-- Section 9.2: the abelianization of `Δ*(p, q, r)` has exponent `2`. -/
theorem sec_9_2_exponent (p q r : ℕ) (x : Abelianization (TriangleReflectionGroup p q r)) :
    x ^ 2 = 1 :=
  sec_9_2_exponent_proof p q r x

/-- Section 9.2: the abelianization of the NEC group of signature `(0; +; [p]; {(r)})` is
`ℤ/p ⊕ ℤ/2`. -/
theorem sec_9_2_abelianization (p r : ℕ) :
    Nonempty (Abelianization (NECGroup ⟨0, true, [p], [[r]]⟩) ≃*
      Multiplicative (ZMod p × ZMod 2)) :=
  sec_9_2_abelianization_proof p r

/-- Theorem B(2), given the four inputs: every hyperbolic triangle reflection group
`Δ*(p, q, r)` is profinitely rigid in the absolute sense. -/
theorem thm_B_2 (h71 : SurfaceGroupsRigid) (hS : SurfaceSubgroupInput) (hR : RealizationInput)
    (hF : FuchsianInput) (p q r : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (h : 1 / (p : ℚ) + 1 / (q : ℚ) + 1 / (r : ℚ) < 1) :
    AbsolutelyProfinitelyRigid (TriangleReflectionGroup p q r) :=
  thm_B_2_proof h71 hS hR hF p q r hp hq hr h

/-! ## Section 9.3: compact right-angled hyperbolic polygon groups -/

/-- Section 9.3: the signature `(0; +; []; {(2, …, 2)})` with `m` corners presents the right-angled
`m`-gon group. -/
theorem sec_9_3_presentation (m : ℕ) (hm : 0 < m) :
    Nonempty (NECGroup ⟨0, true, [], [List.replicate m 2]⟩ ≃* RightAngledPolygonGroup m) :=
  sec_9_3_presentation_proof m hm

/-- Section 9.3: the abelianization of the right-angled `m`-gon group is `(ℤ/2)^m`. -/
theorem sec_9_3_abelianization (m : ℕ) (hm : 0 < m) :
    Nonempty (Abelianization (RightAngledPolygonGroup m) ≃*
      Multiplicative (Fin m → ZMod 2)) :=
  sec_9_3_abelianization_proof m hm

/-- Section 9.3, Case 1: the abelianization of the NEC group of signature
`(1; -; [2, …, 2]; {})`, with `u ≥ 1` cone points, is `ℤ/4 ⊕ (ℤ/2)^(u-1)`. -/
theorem sec_9_3_case_1 (u : ℕ) (hu : 1 ≤ u) :
    Nonempty (Abelianization (NECGroup ⟨1, false, List.replicate u 2, []⟩) ≃*
      Multiplicative (ZMod 4 × (Fin (u - 1) → ZMod 2))) :=
  sec_9_3_case_1_proof u hu

/-- Section 9.3, Case 2: the abelianization of the NEC group of signature
`(0; +; [2, …, 2]; {(2, …, 2)})`, with `u` cone points and `s` corners, is `(ℤ/2)^(u+s)` if `s ≥ 1`,
and `(ℤ/2)^(u+1)` if `s = 0`. -/
theorem sec_9_3_case_2 (u s : ℕ) :
    Nonempty (Abelianization (NECGroup ⟨0, true, List.replicate u 2, [List.replicate s 2]⟩) ≃*
      Multiplicative (Fin (u + max s 1) → ZMod 2)) :=
  sec_9_3_case_2_proof u s

/-- Theorem B(3), given the four inputs: every compact right-angled hyperbolic `m`-gon group,
`m ≥ 5`, is profinitely rigid in the absolute sense. -/
theorem thm_B_3 (h71 : SurfaceGroupsRigid) (hS : SurfaceSubgroupInput) (hR : RealizationInput)
    (hF : FuchsianInput) (m : ℕ) (hm : 5 ≤ m) :
    AbsolutelyProfinitelyRigid (RightAngledPolygonGroup m) :=
  thm_B_3_proof h71 hS hR hF m hm

end NECRigidity
