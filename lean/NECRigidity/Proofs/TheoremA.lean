-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NECRigidity.Defs.Inputs
public import NECRigidity.Proofs.Abelian
public import NECRigidity.Proofs.Realization
public import NECRigidity.Proofs.Signature
public import NECRigidity.Proofs.TheoremB

/-!
# Theorems A and B from the four inputs
-/

@[expose] public section

namespace NECRigidity

theorem thm_A_1_2_proof (h71 : SurfaceGroupsRigid) (hS : SurfaceSubgroupInput) (hR : RealizationInput)
    (hF : FuchsianInput) (σ : NECSignature) (hσ : σ.IsProper) (hχ : σ.chi < 0)
    (Λ : Type) [Group Λ] (hfg : Group.FG Λ) (hrf : Group.ResiduallyFinite Λ)
    (φ : Completion Λ ≃ₜ* Completion (NECGroup σ)) :
    ∃ (σ' : NECSignature) (e : Λ ≃* NECGroup σ'), σ'.IsProper ∧ σ'.chi = σ.chi ∧
      Nonempty (Abelianization Λ ≃* Abelianization (NECGroup σ)) ∧
      φ '' closure (toCompletion Λ '' (σ'.sign.ker.comap e.toMonoidHom : Set Λ)) =
        closure (toCompletion (NECGroup σ) '' (σ.sign.ker : Set (NECGroup σ))) ∧
      Nonempty (σ'.sign.ker ≃* σ.sign.ker) := by
  obtain ⟨σ', e, hσ', hχ', hcl, hq⟩ := real_main h71 hS hR σ hσ hχ Λ hfg hrf φ
  obtain ⟨hiso, hf⟩ := hF σ σ' hσ hχ hσ' hχ' hq
  have hsame : SameFiniteQuotients Λ (NECGroup σ) :=
    (sec_1_completion_proof Λ (NECGroup σ) hfg (necGroup_fg σ)).mpr ⟨φ⟩
  refine ⟨σ', e, hσ', ?_, prop_8_3_abelianization_proof Λ _ hfg (necGroup_fg σ) hsame, hcl, hiso⟩
  have h := lemma_8_4_chi_proof σ' hσ'
  rw [hf, lemma_8_4_chi_proof σ hσ] at h
  exact (mul_left_cancel₀ two_ne_zero h).symm

/-- The signature form of Theorem A(1), (2). -/
theorem thmA_signature_form (h71 : SurfaceGroupsRigid) (hS : SurfaceSubgroupInput) (hR : RealizationInput)
    (hF : FuchsianInput) : TheoremASignatureForm := by
  intro σ hσ hχ Λ _ hfg hrf hsame
  obtain ⟨φ⟩ := (sec_1_completion_proof Λ (NECGroup σ) hfg (necGroup_fg σ)).mp hsame
  obtain ⟨σ', e, hσ', hχ', -, hq⟩ := real_main h71 hS hR σ hσ hχ Λ hfg hrf φ
  exact ⟨σ', hσ', ⟨e⟩, (hF σ σ' hσ hχ hσ' hχ' hq).2⟩

theorem thmA_3_of (hA : TheoremASignatureForm) (σ : NECSignature) (hσ : σ.IsProper)
    (hχ : σ.chi < 0) : HasFiniteAbsoluteGenus (NECGroup σ) := by
  have : Finite {σ' : NECSignature | σ'.IsProper ∧ σ'.fuchsian = σ.fuchsian} :=
    thm_A_3_signatures_proof σ.fuchsian
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin
    {σ' : NECSignature | σ'.IsProper ∧ σ'.fuchsian = σ.fuchsian}
  refine ⟨n, fun i => GrpCat.of (NECGroup (e.symm i).1), fun Λ _ hfg hrf hq => ?_⟩
  obtain ⟨σ', hσ', he, hf⟩ := hA σ hσ hχ Λ hfg hrf hq
  refine ⟨e ⟨σ', hσ', hf⟩, ?_⟩
  change Nonempty (Λ ≃* NECGroup (e.symm (e ⟨σ', hσ', hf⟩)).1)
  rw [e.symm_apply_apply]
  exact he

theorem thm_A_3_proof (h71 : SurfaceGroupsRigid) (hS : SurfaceSubgroupInput) (hR : RealizationInput)
    (hF : FuchsianInput) (σ : NECSignature) (hσ : σ.IsProper) (hχ : σ.chi < 0) :
    HasFiniteAbsoluteGenus (NECGroup σ) :=
  thmA_3_of (thmA_signature_form h71 hS hR hF) σ hσ hχ

theorem thm_B_1_proof (h71 : SurfaceGroupsRigid) (hS : SurfaceSubgroupInput) (hR : RealizationInput)
    (hF : FuchsianInput) (k : ℕ) (hk : 1 ≤ k) :
    AbsolutelyProfinitelyRigid (NonorientableSurfaceGroup k) :=
  thmB_1_of (thmA_signature_form h71 hS hR hF) k hk

theorem thm_B_2_proof (h71 : SurfaceGroupsRigid) (hS : SurfaceSubgroupInput) (hR : RealizationInput)
    (hF : FuchsianInput) (p q r : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (h : 1 / (p : ℚ) + 1 / (q : ℚ) + 1 / (r : ℚ) < 1) :
    AbsolutelyProfinitelyRigid (TriangleReflectionGroup p q r) :=
  thmB_2_of (thmA_signature_form h71 hS hR hF) p q r hp hq hr h

theorem thm_B_3_proof (h71 : SurfaceGroupsRigid) (hS : SurfaceSubgroupInput) (hR : RealizationInput)
    (hF : FuchsianInput) (m : ℕ) (hm : 5 ≤ m) :
    AbsolutelyProfinitelyRigid (RightAngledPolygonGroup m) :=
  thmB_3_of (thmA_signature_form h71 hS hR hF) m hm

end NECRigidity
