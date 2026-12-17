-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.Tactic.Group

/-!
# Uniqueness of extensions with centerless kernel

Two extensions of `Q` by a group `S` with trivial center that induce the same outer action are
isomorphic, by an isomorphism that is the identity on `S` and on `Q`.

The isomorphism sends `e₁ : E₁` to the unique `e₂ : E₂` with the same image in `Q` and the same
conjugation action on `S` (`ext_Compat`).
-/

@[expose] public section

namespace NECRigidity

section Compat

variable {S Q E₁ E₂ : Type*} [Group S] [Group Q] [Group E₁] [Group E₂]

/-- `e₁` and `e₂` have the same image in `Q` and the same conjugation action on `S`. -/
def ext_Compat (i₁ : S →* E₁) (p₁ : E₁ →* Q) (i₂ : S →* E₂) (p₂ : E₂ →* Q)
    (e₁ : E₁) (e₂ : E₂) : Prop :=
  p₁ e₁ = p₂ e₂ ∧ ∀ x : S, ∃ y : S, i₁ y = e₁ * i₁ x * e₁⁻¹ ∧ i₂ y = e₂ * i₂ x * e₂⁻¹

theorem ext_compat_symm {i₁ : S →* E₁} {p₁ : E₁ →* Q} {i₂ : S →* E₂} {p₂ : E₂ →* Q}
    {e₁ : E₁} {e₂ : E₂} (h : ext_Compat i₁ p₁ i₂ p₂ e₁ e₂) : ext_Compat i₂ p₂ i₁ p₁ e₂ e₁ :=
  ⟨h.1.symm, fun x => (h.2 x).imp fun _ hy => hy.symm⟩

theorem ext_compat_mul {i₁ : S →* E₁} {p₁ : E₁ →* Q} {i₂ : S →* E₂} {p₂ : E₂ →* Q}
    {e₁ e₁' : E₁} {e₂ e₂' : E₂} (h : ext_Compat i₁ p₁ i₂ p₂ e₁ e₂)
    (h' : ext_Compat i₁ p₁ i₂ p₂ e₁' e₂') : ext_Compat i₁ p₁ i₂ p₂ (e₁ * e₁') (e₂ * e₂') := by
  refine ⟨by rw [map_mul, map_mul, h.1, h'.1], fun x => ?_⟩
  obtain ⟨y, hy₁, hy₂⟩ := h'.2 x
  obtain ⟨z, hz₁, hz₂⟩ := h.2 y
  exact ⟨z, by rw [hz₁, hy₁]; group, by rw [hz₂, hy₂]; group⟩

/-- The kernel of `p` is the image of `i`. -/
theorem ext_map_eq_one {i : S →* E₁} {p : E₁ →* Q} (h : i.range = p.ker) (s : S) : p (i s) = 1 :=
  MonoidHom.mem_ker.1 (h ▸ MonoidHom.mem_range.2 ⟨s, rfl⟩)

/-- The kernel of `p` is the image of `i`. -/
theorem ext_exists_of_map_eq_one {i : S →* E₁} {p : E₁ →* Q} (h : i.range = p.ker) {e : E₁}
    (he : p e = 1) : ∃ s, i s = e :=
  MonoidHom.mem_range.1 (h ▸ MonoidHom.mem_ker.2 he)

theorem ext_compat_incl {i₁ : S →* E₁} {p₁ : E₁ →* Q} {i₂ : S →* E₂} {p₂ : E₂ →* Q}
    (h₁ : i₁.range = p₁.ker) (h₂ : i₂.range = p₂.ker) (s : S) :
    ext_Compat i₁ p₁ i₂ p₂ (i₁ s) (i₂ s) :=
  ⟨by rw [ext_map_eq_one h₁, ext_map_eq_one h₂],
    fun x => ⟨s * x * s⁻¹, by simp only [map_mul, map_inv], by simp only [map_mul, map_inv]⟩⟩

/-- An element of `E₂` is determined by its image in `Q` and its conjugation action on `S`. -/
theorem ext_compat_unique (hS : Subgroup.center S = ⊥) {i₁ : S →* E₁} {p₁ : E₁ →* Q}
    (hi₁ : Function.Injective i₁) {i₂ : S →* E₂} {p₂ : E₂ →* Q} (hi₂ : Function.Injective i₂)
    (h₂ : i₂.range = p₂.ker) {e₁ : E₁} {e₂ e₂' : E₂} (h : ext_Compat i₁ p₁ i₂ p₂ e₁ e₂)
    (h' : ext_Compat i₁ p₁ i₂ p₂ e₁ e₂') : e₂ = e₂' := by
  obtain ⟨t, ht⟩ := ext_exists_of_map_eq_one h₂ (e := e₂⁻¹ * e₂')
    (by rw [map_mul, map_inv, ← h.1, ← h'.1, inv_mul_cancel])
  have hcenter : t ∈ Subgroup.center S := by
    refine Subgroup.mem_center_iff.2 fun x => hi₂ ?_
    obtain ⟨y, hy₁, hy₂⟩ := h.2 x
    obtain ⟨y', hy₁', hy₂'⟩ := h'.2 x
    obtain rfl : y = y' := hi₁ (hy₁.trans hy₁'.symm)
    have hconj : e₂ * i₂ x * e₂⁻¹ = e₂' * i₂ x * e₂'⁻¹ := hy₂.symm.trans hy₂'
    rw [map_mul, map_mul, ht]
    calc i₂ x * (e₂⁻¹ * e₂') = e₂⁻¹ * (e₂ * i₂ x * e₂⁻¹) * e₂' := by group
      _ = e₂⁻¹ * e₂' * i₂ x := by rw [hconj]; group
  rw [hS, Subgroup.mem_bot] at hcenter
  rw [hcenter, map_one] at ht
  exact inv_mul_eq_one.1 ht.symm

end Compat

/-- Lemma 8.2 (centerless extension uniqueness). Let `S` have trivial center, and let
`1 → S → E₁ → Q → 1` and `1 → S → E₂ → Q → 1` be exact sequences that induce the same outer action.
Then `E₁ ≅ E₂`, by an isomorphism that is the identity on `S` and on `Q`. -/
theorem lemma_8_2_proof {S Q E₁ E₂ : Type*} [Group S] [Group Q] [Group E₁] [Group E₂]
    (hS : Subgroup.center S = ⊥)
    (i₁ : S →* E₁) (p₁ : E₁ →* Q) (hi₁ : Function.Injective i₁) (hp₁ : Function.Surjective p₁)
    (h₁ : i₁.range = p₁.ker)
    (i₂ : S →* E₂) (p₂ : E₂ →* Q) (hi₂ : Function.Injective i₂) (hp₂ : Function.Surjective p₂)
    (h₂ : i₂.range = p₂.ker)
    (hout : ∀ (e₁ : E₁) (e₂ : E₂), p₁ e₁ = p₂ e₂ → ∃ s : S, ∀ x y : S,
      i₁ y = e₁ * i₁ x * e₁⁻¹ → i₂ (s * y * s⁻¹) = e₂ * i₂ x * e₂⁻¹) :
    ∃ e : E₁ ≃* E₂, (∀ x, e (i₁ x) = i₂ x) ∧ ∀ y, p₂ (e y) = p₁ y := by
  -- Correct an arbitrary lift by an element of `S`.
  have hexists : ∀ e₁ : E₁, ∃ e₂ : E₂, ext_Compat i₁ p₁ i₂ p₂ e₁ e₂ := by
    intro e₁
    obtain ⟨e₂, he₂⟩ := hp₂ (p₁ e₁)
    obtain ⟨s, hs⟩ := hout e₁ e₂ he₂.symm
    refine ⟨(i₂ s)⁻¹ * e₂, ?_, fun x => ?_⟩
    · rw [map_mul, map_inv, ext_map_eq_one h₂, inv_one, one_mul, he₂]
    · obtain ⟨y, hy⟩ := ext_exists_of_map_eq_one h₁ (e := e₁ * i₁ x * e₁⁻¹)
        (by rw [map_mul, map_mul, map_inv, ext_map_eq_one h₁, mul_one, mul_inv_cancel])
      refine ⟨y, hy, ?_⟩
      have hconj := hs x y hy
      rw [map_mul, map_mul, map_inv] at hconj
      calc i₂ y = (i₂ s)⁻¹ * (i₂ s * i₂ y * (i₂ s)⁻¹) * i₂ s := by group
        _ = (i₂ s)⁻¹ * e₂ * i₂ x * ((i₂ s)⁻¹ * e₂)⁻¹ := by rw [hconj]; group
  have hunique : ∀ {e₁ : E₁} {e₂ e₂' : E₂}, ext_Compat i₁ p₁ i₂ p₂ e₁ e₂ →
      ext_Compat i₁ p₁ i₂ p₂ e₁ e₂' → e₂ = e₂' := ext_compat_unique hS hi₁ hi₂ h₂
  choose f hf using hexists
  have hincl : ∀ x, f (i₁ x) = i₂ x := fun x => hunique (hf _) (ext_compat_incl h₁ h₂ x)
  let φ : E₁ →* E₂ :=
    MonoidHom.mk' f fun a b => hunique (hf _) (ext_compat_mul (hf a) (hf b))
  have hinj : Function.Injective φ := by
    intro a b hab
    have hb : ext_Compat i₁ p₁ i₂ p₂ b (f a) := (show f a = f b from hab) ▸ hf b
    exact ext_compat_unique hS hi₂ hi₁ h₁ (ext_compat_symm (hf a)) (ext_compat_symm hb)
  have hsurj : Function.Surjective φ := by
    intro e₂
    obtain ⟨e₁, he₁⟩ := hp₁ (p₂ e₂)
    obtain ⟨t, ht⟩ := ext_exists_of_map_eq_one h₂ (e := (f e₁)⁻¹ * e₂)
      (by rw [map_mul, map_inv, ← (hf e₁).1, he₁, inv_mul_cancel])
    refine ⟨e₁ * i₁ t, ?_⟩
    rw [map_mul]
    change f e₁ * f (i₁ t) = e₂
    rw [hincl, ht, mul_inv_cancel_left]
  exact ⟨MulEquiv.ofBijective φ ⟨hinj, hsurj⟩, hincl, fun y => (hf y).1.symm⟩

end NECRigidity
