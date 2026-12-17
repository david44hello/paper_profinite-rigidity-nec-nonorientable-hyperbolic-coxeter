-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import NECRigidity.Proofs.Abelian
public import NECRigidity.Proofs.Abelianizations
public import NECRigidity.Proofs.Basic
public import NECRigidity.Proofs.LowGenus
public import NECRigidity.Proofs.Presentations
public import NECRigidity.Proofs.SignatureForm
public import NECRigidity.Proofs.SurfaceSignature

/-!
# Theorem B from the signature form of Theorem A

A group with the finite quotients of `NECGroup σ` is some `NECGroup σ'` with the same Fuchsian
signature. For each family, the abelianization and the finite quotients leave only `σ' = σ`, up to
the order of the corner orders.
-/

@[expose] public section

namespace NECRigidity

/-- The common frame of the three families. -/
theorem thmB_rigid_of_signature (hA : TheoremASignatureForm) (σ : NECSignature) (hσ : σ.IsProper)
    (hχ : σ.chi < 0) {Γ : Type} [Group Γ] (e : NECGroup σ ≃* Γ)
    (H : ∀ σ' : NECSignature, σ'.IsProper → σ'.fuchsian = σ.fuchsian →
      SameFiniteQuotients (NECGroup σ') Γ → Nonempty (NECGroup σ' ≃* Γ)) :
    AbsolutelyProfinitelyRigid Γ := by
  intro Λ _ hfg hrf hq
  have hq' : SameFiniteQuotients Λ (NECGroup σ) :=
    hq.trans (SameFiniteQuotients.of_mulEquiv e).symm
  obtain ⟨σ', hσ', ⟨f⟩, hf⟩ := hA σ hσ hχ Λ hfg hrf hq'
  obtain ⟨g⟩ := H σ' hσ' hf ((SameFiniteQuotients.of_mulEquiv f).symm.trans hq)
  exact ⟨f.trans g⟩

/-- A group isomorphic to `NECGroup σ` is finitely generated. -/
theorem thmB_fg {σ : NECSignature} {Γ : Type} [Group Γ] (e : NECGroup σ ≃* Γ) : Group.FG Γ := by
  have := necGroup_fg σ
  exact Group.fg_of_surjective (f := e.toMonoidHom) e.surjective

/-- The two solutions of `α g + k = 1`. -/
theorem thmB_genus_zero (σ : NECSignature) (hσ : σ.IsProper) (h : σ.fuchsian.1 = 0) :
    (∃ c, σ = ⟨1, false, c, []⟩) ∨ ∃ c l, σ = ⟨0, true, c, [l]⟩ := by
  obtain ⟨g, o, c, t⟩ := σ
  obtain ⟨-, -, h1, h2⟩ := hσ
  cases o with
  | false =>
    have hg : 1 ≤ g := h2 rfl
    have h' : 1 * g + t.length - 1 = 0 := h
    have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
    subst ht
    have hg' : g = 1 := by simpa using (show g + 0 = 1 by simp at h'; omega)
    subst hg'
    exact Or.inl ⟨c, rfl⟩
  | true =>
    have ht : 0 < t.length := List.length_pos_iff.mpr (h1 rfl)
    have h' : 2 * g + t.length - 1 = 0 := h
    have hg : g = 0 := by omega
    obtain ⟨l, rfl⟩ := List.length_eq_one_iff.mp (show t.length = 1 by omega)
    subst hg
    exact Or.inr ⟨c, l, rfl⟩

/-- Isomorphic abelianizations: if every square in `Abelianization Γ` is trivial, the same holds in
any group isomorphic to `Abelianization Λ`. -/
theorem thmB_exponent_two {Λ Γ A : Type} [Group Λ] [Group Γ] [Group A] (hΛ : Group.FG Λ)
    (hΓ : Group.FG Γ) (hq : SameFiniteQuotients Λ Γ) (h2 : ∀ x : Abelianization Γ, x ^ 2 = 1)
    (e : Abelianization Λ ≃* A) (a : A) : a ^ 2 = 1 := by
  obtain ⟨f⟩ := prop_8_3_abelianization_proof Λ Γ hΛ hΓ hq
  have h := h2 (f (e.symm a))
  rw [← map_pow, ← map_pow] at h
  exact e.symm.injective (f.injective (by rw [h, map_one, map_one]))

theorem thmB_card (n : ℕ) : Nat.card (Multiplicative (Fin n → ZMod 2)) = 2 ^ n := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

theorem thmB_1_of (hA : TheoremASignatureForm) (k : ℕ) (hk : 1 ≤ k) :
    AbsolutelyProfinitelyRigid (NonorientableSurfaceGroup k) := by
  rcases Nat.lt_or_ge 2 k with h3 | h2
  · obtain ⟨e⟩ := sec_9_1_presentation_proof k
    have hk3 : (3 : ℚ) ≤ k := by exact_mod_cast h3
    refine thmB_rigid_of_signature hA ⟨k, false, [], []⟩ ?_ ?_ e ?_
    · exact ⟨by simp, by simp, by simp, fun _ => hk⟩
    · simp only [NECSignature.chi, NECSignature.alpha, List.length_nil, List.map_nil,
        List.sum_nil, List.flatten_nil]
      norm_num
      linarith
    · intro σ' hσ' hf hq
      have hf' : σ'.fuchsian = (k - 1, 0) := by
        rw [hf]
        simp [NECSignature.fuchsian, NECSignature.alpha]
      rw [sec_9_1_signature_proof k h3 σ' hσ' hf' hq]
      exact ⟨e⟩
  · exact thm_B_1_low_proof k hk h2

theorem thmB_2_of (hA : TheoremASignatureForm) (p q r : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hr : 2 ≤ r) (h : 1 / (p : ℚ) + 1 / (q : ℚ) + 1 / (r : ℚ) < 1) :
    AbsolutelyProfinitelyRigid (TriangleReflectionGroup p q r) := by
  obtain ⟨e⟩ := sec_9_2_presentation_proof p q r [p, q, r] (List.Perm.refl _)
  refine thmB_rigid_of_signature hA ⟨0, true, [], [[p, q, r]]⟩ ?_ ?_ e ?_
  · refine ⟨by simp, ?_, by simp, by simp⟩
    intro s hs b hb
    simp only [List.mem_singleton] at hs
    subst hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> assumption
  · simp only [NECSignature.chi, NECSignature.alpha, List.length_cons, List.length_nil,
      List.map_nil, List.sum_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.map_cons, List.sum_cons]
    norm_num at h ⊢
    linarith
  · intro σ' hσ' hf hquot
    have hf1 : σ'.fuchsian.1 = 0 := by rw [hf]; simp [NECSignature.fuchsian]
    have hf2 : σ'.fuchsian.2 = ({p, q, r} : Multiset ℕ) := by
      rw [hf]; simp [NECSignature.fuchsian]; rfl
    have hfgσ := necGroup_fg σ'
    have hfgΓ : Group.FG (TriangleReflectionGroup p q r) :=
      thmB_fg e
    rcases thmB_genus_zero σ' hσ' hf1 with ⟨c, rfl⟩ | ⟨c, l, rfl⟩
    · have hcard := congrArg Multiset.card hf2
      simp [NECSignature.fuchsian] at hcard
      omega
    · have hcard := congrArg Multiset.card hf2
      simp [NECSignature.fuchsian] at hcard
      rcases c with _ | ⟨a, c⟩
      · refine sec_9_2_presentation_proof p q r l ?_
        have : (l : Multiset ℕ) = ({p, q, r} : Multiset ℕ) := by
          simpa [NECSignature.fuchsian] using hf2
        exact Multiset.coe_eq_coe.mp this
      · exfalso
        simp only [List.length_cons] at hcard
        have hc : c = [] := List.length_eq_zero_iff.mp (by omega)
        subst hc
        obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (show l.length = 1 by simp at hcard; omega)
        have ha : 2 ≤ a := hσ'.1 a (by simp)
        obtain ⟨f⟩ := sec_9_2_abelianization_proof a b
        have hsq := thmB_exponent_two hfgσ hfgΓ hquot (sec_9_2_exponent_proof p q r) f
          (Multiplicative.ofAdd ((1 : ZMod a), (0 : ZMod 2)))
        have h2a : ((2 : ℕ) : ZMod a) = 0 := by
          have := congrArg (fun z => (Multiplicative.toAdd z).1) hsq
          simpa [toAdd_pow, two_mul, one_add_one_eq_two] using this
        have ha2 : a = 2 :=
          le_antisymm (Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 a).mp h2a)) ha
        have hsum := congrArg (fun s : Multiset ℕ => (s.map fun n : ℕ => 1 / (n : ℚ)).sum) hf2
        simp [NECSignature.fuchsian] at hsum
        have hb : (0 : ℚ) ≤ (b : ℚ)⁻¹ := by positivity
        subst ha2
        norm_num at hsum h
        linarith

theorem thmB_3_of (hA : TheoremASignatureForm) (m : ℕ) (hm : 5 ≤ m) :
    AbsolutelyProfinitelyRigid (RightAngledPolygonGroup m) := by
  have hm0 : 0 < m := by omega
  obtain ⟨e⟩ := sec_9_3_presentation_proof m hm0
  obtain ⟨ab⟩ := sec_9_3_abelianization_proof m hm0
  have hsqΓ : ∀ x : Abelianization (RightAngledPolygonGroup m), x ^ 2 = 1 := by
    intro x
    apply ab.injective
    rw [map_pow, map_one]
    apply Multiplicative.toAdd.injective
    funext i
    simp only [toAdd_pow, toAdd_one, Pi.smul_apply, Pi.zero_apply]
    generalize Multiplicative.toAdd (ab x) i = z
    revert z
    decide
  refine thmB_rigid_of_signature hA ⟨0, true, [], [List.replicate m 2]⟩ ?_ ?_ e ?_
  · refine ⟨by simp, ?_, by simp, by simp⟩
    intro s hs b hb
    simp only [List.mem_singleton] at hs
    subst hs
    exact (List.eq_of_mem_replicate hb).ge
  · have hm5 : (5 : ℚ) ≤ m := by exact_mod_cast hm
    simp only [NECSignature.chi, NECSignature.alpha, List.length_cons, List.length_nil,
      List.map_nil, List.sum_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    norm_num
    linarith
  · intro σ' hσ' hf hquot
    have hf1 : σ'.fuchsian.1 = 0 := by rw [hf]; simp [NECSignature.fuchsian]
    have hf2 : σ'.fuchsian.2 = Multiset.replicate m 2 := by
      rw [hf]; simp [NECSignature.fuchsian]; rfl
    have hfgσ := necGroup_fg σ'
    have hfgΓ : Group.FG (RightAngledPolygonGroup m) :=
      thmB_fg e
    have hcard := congrArg Multiset.card hf2
    rcases thmB_genus_zero σ' hσ' hf1 with ⟨c, rfl⟩ | ⟨c, l, rfl⟩
    · exfalso
      have hc : c = List.replicate c.length 2 := by
        refine List.eq_replicate_of_mem fun b hb => ?_
        refine Multiset.eq_of_mem_replicate (n := m) ?_
        rw [← hf2]
        simp [NECSignature.fuchsian, hb]
      simp [NECSignature.fuchsian] at hcard
      generalize c.length = u at hc hcard
      subst hc
      obtain ⟨f⟩ := sec_9_3_case_1_proof u (by omega)
      have hsq := thmB_exponent_two hfgσ hfgΓ hquot hsqΓ f
        (Multiplicative.ofAdd ((1 : ZMod 4), 0))
      have := congrArg (fun z => (Multiplicative.toAdd z).1) hsq
      simp [toAdd_pow] at this
      revert this
      decide
    · have hc : c = List.replicate c.length 2 := by
        refine List.eq_replicate_of_mem fun b hb => ?_
        refine Multiset.eq_of_mem_replicate (n := m) ?_
        rw [← hf2]
        simp [NECSignature.fuchsian, hb]
      have hl : l = List.replicate l.length 2 := by
        refine List.eq_replicate_of_mem fun b hb => ?_
        refine Multiset.eq_of_mem_replicate (n := m) ?_
        rw [← hf2]
        simp [NECSignature.fuchsian, hb]
      simp [NECSignature.fuchsian] at hcard
      generalize c.length = u at hc hcard
      generalize l.length = s at hl hcard
      subst hc hl
      obtain ⟨f⟩ := sec_9_3_case_2_proof u s
      obtain ⟨g⟩ := prop_8_3_abelianization_proof _ _ hfgσ hfgΓ hquot
      have hcount := Nat.card_congr ((f.symm.trans g).trans ab).toEquiv
      have hpow : 2 ^ (u + max s 1) = 2 ^ m := by
        rwa [thmB_card, thmB_card] at hcount
      have hexp : u + max s 1 = m := Nat.pow_right_injective (le_refl 2) hpow
      obtain rfl : u = 0 := by omega
      obtain rfl : s = m := by omega
      exact ⟨e⟩

end NECRigidity
