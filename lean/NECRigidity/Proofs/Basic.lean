-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NECRigidity.Defs.Basic
public import NECRigidity.Defs.Signature
public import NECRigidity.Proofs.Finiteness
public import NECRigidity.Proofs.HomCount

/-!
# Basic facts on finite quotients

`SameFiniteQuotients` is an equivalence relation that is invariant under isomorphism, and finitely
generated groups with the same finite quotients have equally many homomorphisms to each finite group.
-/

@[expose] public section

namespace NECRigidity

theorem SameFiniteQuotients.symm {Λ Γ : Type} [Group Λ] [Group Γ]
    (h : SameFiniteQuotients Λ Γ) : SameFiniteQuotients Γ Λ :=
  fun Q _ _ => (h Q).symm

theorem SameFiniteQuotients.trans {Λ Γ Δ : Type} [Group Λ] [Group Γ] [Group Δ]
    (h : SameFiniteQuotients Λ Γ) (h' : SameFiniteQuotients Γ Δ) : SameFiniteQuotients Λ Δ :=
  fun Q _ _ => (h Q).trans (h' Q)

theorem SameFiniteQuotients.of_mulEquiv {Λ Γ : Type} [Group Λ] [Group Γ] (e : Λ ≃* Γ) :
    SameFiniteQuotients Λ Γ := fun _ _ _ =>
  ⟨fun ⟨f, hf⟩ => ⟨f.comp e.symm.toMonoidHom, hf.comp e.symm.surjective⟩,
    fun ⟨f, hf⟩ => ⟨f.comp e.toMonoidHom, hf.comp e.surjective⟩⟩

/-- Absolute profinite rigidity is invariant under isomorphism. -/
theorem AbsolutelyProfinitelyRigid.of_mulEquiv {Γ Δ : Type} [Group Γ] [Group Δ] (e : Γ ≃* Δ)
    (h : AbsolutelyProfinitelyRigid Γ) : AbsolutelyProfinitelyRigid Δ := by
  intro Λ _ hfg hrf hq
  obtain ⟨f⟩ := h Λ hfg hrf (hq.trans (SameFiniteQuotients.of_mulEquiv e).symm)
  exact ⟨f.trans e⟩

/-- Finitely generated groups with the same finite quotients have equally many homomorphisms to
each finite group. -/
theorem card_hom_eq {Λ Γ : Type} [Group Λ] [Group Γ] (hΛ : Group.FG Λ) (hΓ : Group.FG Γ)
    (h : SameFiniteQuotients Λ Γ) (Q : Type) [Group Q] [Finite Q] :
    Nat.card (Λ →* Q) = Nat.card (Γ →* Q) :=
  card_hom_eq_proof hΛ hΓ h Q

/-- `NECGroup σ` is finitely generated. -/
theorem necGroup_fg (σ : NECSignature) : Group.FG (NECGroup σ) :=
  necGroup_fg_proof σ

end NECRigidity
