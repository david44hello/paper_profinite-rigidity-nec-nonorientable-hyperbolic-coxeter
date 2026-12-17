-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NECRigidity.Defs.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Finite families of homomorphisms

A finite family of homomorphisms to a finite group is detected by a single finite
quotient, namely the image of the diagonal map. Transferring that quotient preserves
the entire joint image of the family.
-/

public section
namespace NECRigidity

variable {G H Q : Type} [Group G] [Group H] [Group Q] [Finite Q]

/-- Transport all values of a finite family at once to a group with the same finite quotients. -/
theorem transfer_hom_family {ι : Type} [Finite ι] (h : SameFiniteQuotients G H)
    (f : ι → G →* Q) :
    ∃ g : ι → H →* Q, ∀ x : G, ∃ y : H, ∀ i, g i y = f i x := by
  let d : G →* (ι → Q) :=
    { toFun := fun x i => f i x
      map_one' := funext fun i => map_one (f i)
      map_mul' := fun x y => funext fun i => map_mul (f i) x y }
  obtain ⟨p, hp⟩ := (h d.range).mp ⟨d.rangeRestrict, d.rangeRestrict_surjective⟩
  let g (i : ι) : H →* Q :=
    { toFun := fun y => (p y).val i
      map_one' := by rw [map_one]; rfl
      map_mul' := by intro x y; rw [map_mul]; rfl }
  refine ⟨g, fun x => ?_⟩
  obtain ⟨y, hy⟩ := hp (d.rangeRestrict x)
  exact ⟨y, fun i => congrArg (fun z : d.range => z.val i) hy⟩

/-- A homomorphism out of a finitely generated group is determined by finitely many values. -/
theorem finite_homs (hG : Group.FG G) : Finite (G →* Q) := by
  obtain ⟨s, hs, hfin⟩ := Group.fg_iff.mp hG
  let : Finite s := hfin
  refine Finite.of_injective (fun f : G →* Q => fun x : s => f x) ?_
  intro f g heq
  exact MonoidHom.eq_of_eqOn_dense hs fun x hx => congrFun heq ⟨x, hx⟩

private theorem card_hom_le (Q : Type) [Group Q] [Finite Q] (hG : Group.FG G)
    (hH : Group.FG H) (h : SameFiniteQuotients G H) :
    Nat.card (G →* Q) ≤ Nat.card (H →* Q) := by
  let : Finite (G →* Q) := finite_homs hG
  let : Finite (H →* Q) := finite_homs hH
  obtain ⟨g, hg⟩ := transfer_hom_family h (id : (G →* Q) → G →* Q)
  refine Nat.card_le_card_of_injective g ?_
  intro f₁ f₂ heq
  apply MonoidHom.ext
  intro x
  obtain ⟨y, hy⟩ := hg x
  exact (hy f₁).symm.trans ((DFunLike.congr_fun heq y).trans (hy f₂))

/-- The number of homomorphisms to a finite group is determined by the finite quotients. -/
theorem card_hom_eq_proof {Λ Γ : Type} [Group Λ] [Group Γ] (hΛ : Group.FG Λ) (hΓ : Group.FG Γ)
    (h : SameFiniteQuotients Λ Γ) (Q : Type) [Group Q] [Finite Q] :
    Nat.card (Λ →* Q) = Nat.card (Γ →* Q) :=
  Nat.le_antisymm (card_hom_le Q hΛ hΓ h)
    (card_hom_le Q hΓ hΛ (fun R _ _ => (h R).symm))

end NECRigidity
