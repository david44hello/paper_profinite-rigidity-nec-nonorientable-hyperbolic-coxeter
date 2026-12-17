-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import NECRigidity.Defs.Signature

/-!
# Numerical facts on NEC signatures

The relation between the Euler characteristic of a signature and that of its Fuchsian signature,
the count of the cone orders, and the finiteness of the set of signatures with a given Fuchsian
signature.
-/

@[expose] public section

namespace NECRigidity

theorem sig_alpha_pos (σ : NECSignature) : 1 ≤ σ.alpha := by
  unfold NECSignature.alpha
  split <;> omega

/-- The Euler characteristic of a Fuchsian signature with the cone orders of `σ.fuchsian`. -/
theorem sig_fuchsianChi (σ : NECSignature) (g : ℕ) :
    fuchsianChi (g, σ.fuchsian.2) = 2 - 2 * (g : ℚ)
      - 2 * (σ.cone.map fun a : ℕ => 1 - 1 / (a : ℚ)).sum
      - (σ.cycles.flatten.map fun b : ℕ => 1 - 1 / (b : ℚ)).sum := by
  simp only [fuchsianChi, NECSignature.fuchsian, Multiset.map_add, Multiset.sum_add,
    Multiset.map_coe, Multiset.sum_coe]
  ring

theorem lemma_8_4_genus_proof (σ : NECSignature) (g : ℕ) :
    fuchsianChi (g, σ.fuchsian.2) = 2 * σ.chi ↔
      g + 1 = σ.alpha * σ.genus + σ.cycles.length := by
  have hcast : g + 1 = σ.alpha * σ.genus + σ.cycles.length ↔
      (g : ℚ) + 1 = (σ.alpha : ℚ) * σ.genus + σ.cycles.length := by
    exact_mod_cast Iff.rfl
  rw [sig_fuchsianChi, hcast, NECSignature.chi]
  constructor <;> intro h <;> linarith

/-- For a proper signature, the natural subtraction in `fuchsian` is exact. -/
theorem sig_genus_exact (σ : NECSignature) (hσ : σ.IsProper) :
    σ.fuchsian.1 + 1 = σ.alpha * σ.genus + σ.cycles.length := by
  obtain ⟨-, -, hplus, hminus⟩ := hσ
  have hpos : 1 ≤ σ.alpha * σ.genus + σ.cycles.length := by
    cases hs : σ.orientable with
    | true => exact le_add_left (List.length_pos_iff.mpr (hplus hs))
    | false => exact le_add_right (Nat.mul_pos (sig_alpha_pos σ) (hminus hs))
  exact Nat.sub_add_cancel hpos

theorem lemma_8_4_chi_proof (σ : NECSignature) (hσ : σ.IsProper) :
    fuchsianChi σ.fuchsian = 2 * σ.chi :=
  (lemma_8_4_genus_proof σ σ.fuchsian.1).mpr (sig_genus_exact σ hσ)

theorem lemma_8_4_card_proof (σ : NECSignature) :
    Multiset.card σ.fuchsian.2 = 2 * σ.cone.length + (σ.cycles.map List.length).sum := by
  simp only [NECSignature.fuchsian, Multiset.card_add, Multiset.coe_card, List.length_flatten]
  ring

/-- There are finitely many lists of bounded length with entries in a finite set. -/
theorem sig_finite_lists {A : Type*} {D : Set A} (hD : D.Finite) (n : ℕ) :
    {l : List A | (∀ x ∈ l, x ∈ D) ∧ l.length ≤ n}.Finite := by
  have : Finite D := hD
  refine ((List.finite_length_le D n).image (List.map Subtype.val)).subset ?_
  rintro l ⟨hl, hn⟩
  refine ⟨l.attach.map fun x => ⟨x.1, hl x.1 x.2⟩, ?_, ?_⟩
  · simpa using hn
  · simp [List.map_map, Function.comp_def]

theorem thm_A_3_signatures_proof (s : ℕ × Multiset ℕ) :
    {σ : NECSignature | σ.IsProper ∧ σ.fuchsian = s}.Finite := by
  have hD : {x : ℕ | x ∈ s.2}.Finite := s.2.toFinset.finite_toSet.subset fun x hx => by
    simpa using hx
  have hlists := sig_finite_lists hD (Multiset.card s.2)
  let code : NECSignature → ℕ × Bool × List ℕ × List (List ℕ) := fun σ =>
    (σ.genus, σ.orientable, σ.cone, σ.cycles)
  have hcode : Function.Injective code := by
    rintro ⟨g, o, c, k⟩ ⟨g', o', c', k'⟩ h
    simp only [code, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl
  refine (((Set.finite_Iic (s.1 + 1)).prod (Set.finite_univ.prod (hlists.prod
    (sig_finite_lists hlists (s.1 + 1))))).preimage hcode.injOn).subset ?_
  rintro σ ⟨-, rfl⟩
  have hgenus : σ.genus ≤ σ.alpha * σ.genus := Nat.le_mul_of_pos_left _ (sig_alpha_pos σ)
  have hfst : σ.alpha * σ.genus + σ.cycles.length ≤ σ.fuchsian.1 + 1 := by
    simp only [NECSignature.fuchsian]
    omega
  have hcard := lemma_8_4_card_proof σ
  refine ⟨?_, Set.mem_univ _, ⟨?_, ?_⟩, ?_, ?_⟩
  · change σ.genus ≤ σ.fuchsian.1 + 1
    omega
  · intro a ha
    simp only [NECSignature.fuchsian, Set.mem_ofPred_eq, Multiset.mem_add, Multiset.mem_coe]
    exact Or.inl (Or.inl ha)
  · change σ.cone.length ≤ _
    omega
  · intro l hl
    refine ⟨fun b hb => ?_, ?_⟩
    · simp only [NECSignature.fuchsian, Set.mem_ofPred_eq, Multiset.mem_add, Multiset.mem_coe]
      exact Or.inr (List.mem_flatten.mpr ⟨l, hl, hb⟩)
    · have hle : l.length ≤ (σ.cycles.map List.length).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hl)
      omega
  · change σ.cycles.length ≤ σ.fuchsian.1 + 1
    omega

end NECRigidity
