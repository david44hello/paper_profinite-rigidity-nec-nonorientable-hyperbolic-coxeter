-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Schreier
public import NECRigidity.Defs.Inputs
public import NECRigidity.Proofs.Basic
public import NECRigidity.Proofs.Center
public import NECRigidity.Proofs.Extension
public import NECRigidity.Proofs.Orientation
public import NECRigidity.Proofs.Transport

/-!
# The realization argument of Proposition 8.3

Let `S` be a normal surface subgroup of finite index in `Γ = NECGroup σ`. All homomorphisms from `S`
to the Heisenberg group of order `27` factor through one finite quotient `D` of `Γ`. A group `Λ` with
the finite quotients of `Γ` maps onto `D` as well, and the preimage `H` of the image of `S` is again a
surface group. The finite quotient `D` determines the outer action on `S` and on `H` modulo `3`, and it
determines which elements reverse the orientation. So the outer action of `Λ` on `H` is faithful and is
realized by an NEC group, and the two orientation-preserving subgroups have the same finite quotients.
-/

@[expose] public section

namespace NECRigidity

/-! ### Automorphisms that differ by an inner automorphism -/

/-- Characters do not see inner automorphisms. -/
theorem real_char_inner {g : ℕ} (α β : MulAut (SurfaceGroup g)) (s : SurfaceGroup g)
    (h : ∀ t, α t = s * β t * s⁻¹) (u : SurfaceGroup g →* Multiplicative (ZMod 3)) :
    u.comp α.toMonoidHom = u.comp β.toMonoidHom := by
  refine MonoidHom.ext fun t => ?_
  change u (α t) = u (β t)
  rw [h t, map_mul, map_mul, map_inv, mul_comm (u s), mul_assoc, mul_inv_cancel, mul_one]

theorem real_reverses_congr {g : ℕ} (α β : MulAut (SurfaceGroup g))
    (h : ∃ s, ∀ t, α t = s * β t * s⁻¹) : ReversesOrientation α ↔ ReversesOrientation β := by
  obtain ⟨s, hs⟩ := h
  unfold ReversesOrientation
  simp only [real_char_inner α β s hs]

/-- An inner automorphism does not reverse the orientation. -/
theorem real_not_reverses_inner {g : ℕ} (hg : 2 ≤ g) (α : MulAut (SurfaceGroup g))
    (h : ∃ s, ∀ t, α t = s * t * s⁻¹) : ¬ ReversesOrientation α := by
  obtain ⟨s, hs⟩ := h
  intro hrev
  obtain ⟨u, v, huv⟩ := orient_form_ne_zero (g := g) (by omega)
  have h1 : ∀ w : SurfaceGroup g →* Multiplicative (ZMod 3), w.comp α.toMonoidHom = w := by
    intro w
    refine MonoidHom.ext fun t => ?_
    change w (α t) = w t
    rw [hs t, map_mul, map_mul, map_inv, mul_comm (w s), mul_assoc, mul_inv_cancel, mul_one]
  have h2 := hrev u v
  rw [h1 u, h1 v] at h2
  generalize intersectionForm u v = z at h2 huv
  revert z
  decide

/-! ### Conjugation on a normal subgroup that is a surface group -/

section Conj

variable {E : Type} [Group E] (H : Subgroup E) [H.Normal] {g : ℕ} (e : H ≃* SurfaceGroup g)

/-- Conjugation by `x` on the normal subgroup `H ≅ π_1(Σ_g)`. -/
def realConj (x : E) : MulAut (SurfaceGroup g) := (e.symm.trans (MulAut.conjNormal x)).trans e

theorem realConj_apply (x : E) (h : H) : realConj H e x (e h) = e (MulAut.conjNormal x h) := by
  simp [realConj]

theorem realConj_mul (x y : E) (t : SurfaceGroup g) :
    realConj H e (x * y) t = realConj H e x (realConj H e y t) := by
  obtain ⟨h, rfl⟩ := e.surjective t
  simp only [realConj_apply, map_mul, MulAut.mul_apply]

theorem realConj_mem (x : H) (t : SurfaceGroup g) :
    realConj H e x t = e x * t * (e x)⁻¹ := by
  obtain ⟨h, rfl⟩ := e.surjective t
  rw [realConj_apply, ← map_mul, ← map_inv, ← map_mul]
  congr 1

/-- Elements of the same coset act by automorphisms that differ by an inner automorphism. -/
theorem realConj_mk (x y : E) (h : (x : E ⧸ H) = y) :
    ∃ s, ∀ t, realConj H e x t = s * realConj H e y t * s⁻¹ := by
  have hm : y⁻¹ * x ∈ H := QuotientGroup.eq.mp h.symm
  refine ⟨realConj H e y (e ⟨y⁻¹ * x, hm⟩), fun t => ?_⟩
  have hx : x = y * (⟨y⁻¹ * x, hm⟩ : H) := by simp
  conv_lhs => rw [hx]
  rw [realConj_mul, realConj_mem, map_mul, map_mul, map_inv]

end Conj

/-- Restricting a homomorphism to the preimage of a normal subgroup commutes with conjugation. -/
theorem real_comap_conj {E D : Type} [Group E] [Group D] (f : E →* D) (B : Subgroup D) [B.Normal]
    (x : E) (h : B.comap f) :
    f.subgroupComap B (MulAut.conjNormal x h) = MulAut.conjNormal (f x) (f.subgroupComap B h) := by
  apply Subtype.ext
  change f (x * h * x⁻¹) = f x * f h * (f x)⁻¹
  rw [map_mul, map_mul, map_inv]

/-! ### The finite deck quotient -/

/-- A finite quotient of `Γ` through which all homomorphisms from `S` to a finite group `P` factor. -/
theorem real_deck {Γ : Type} [Group Γ] (hΓ : Group.FG Γ) (S : Subgroup Γ) [S.Normal] [S.FiniteIndex]
    (P : Type) [Group P] [Finite P] :
    ∃ (D : Type) (_ : Group D) (_ : Finite D) (q : Γ →* D), Function.Surjective q ∧ q.ker ≤ S ∧
      ∀ (w : S →* P) (x : S), q x = 1 → w x = 1 := by
  have := hΓ
  have hS : Group.FG S := Subgroup.fg_of_index_ne_zero S
  have : Finite (S →* P) := finite_homs hS
  let K : Subgroup S := ⨅ w : S →* P, w.ker
  have hKf : K.FiniteIndex := Subgroup.finiteIndex_iInf fun w => inferInstance
  have hKn : (K.map S.subtype).Normal := by
    refine ⟨?_⟩
    rintro _ ⟨k, hk, rfl⟩ x
    refine ⟨MulAut.conjNormal x k, ?_, by simp [MulAut.conjNormal_apply]⟩
    rw [SetLike.mem_coe, Subgroup.mem_iInf] at hk ⊢
    intro w
    exact hk (w.comp (MulAut.conjNormal x : MulAut S).toMonoidHom)
  have hKi : (K.map S.subtype).FiniteIndex := by
    refine ⟨?_⟩
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero hKf.index_ne_zero Subgroup.FiniteIndex.index_ne_zero
  refine ⟨Γ ⧸ K.map S.subtype, inferInstance, inferInstance, QuotientGroup.mk' _,
    QuotientGroup.mk'_surjective _, ?_, ?_⟩
  · rw [QuotientGroup.ker_mk']
    rintro _ ⟨k, -, rfl⟩
    exact k.2
  · intro w x hx
    have hx' : (x : Γ) ∈ K.map S.subtype := by
      rwa [← QuotientGroup.ker_mk' (K.map S.subtype)]
    obtain ⟨k, hk, hkx⟩ := hx'
    obtain rfl : k = x := Subtype.ext hkx
    exact (Subgroup.mem_iInf.mp hk) w

/-- A homomorphism that is trivial on the kernel of a surjection factors through it. -/
theorem real_factor {G B P : Type} [Group G] [Group B] [Group P] (a : G →* B)
    (ha : Function.Surjective a) (w : G →* P) (h : ∀ x, a x = 1 → w x = 1) :
    ∃ w' : B →* P, w = w'.comp a := by
  refine ⟨a.liftOfSurjective ha ⟨w, fun x hx => h x hx⟩, ?_⟩
  ext x
  exact (MonoidHom.liftOfRightInverse_comp_apply a _ (Function.rightInverse_surjInv ha)
    ⟨w, fun x hx => h x hx⟩ x).symm

/-- If all homomorphisms `H → P` factor through a common quotient `B`, the same holds for every `G`
with the same finite quotients as `H` that maps onto `B`. -/
theorem real_factor_transfer {G H B P : Type} [Group G] [Group H] [Group B] [Group P] [Finite P]
    (hG : Group.FG G) (hH : Group.FG H) (hq : SameFiniteQuotients G H)
    (a : G →* B) (ha : Function.Surjective a) (b : H →* B) (hb : Function.Surjective b)
    (hf : ∀ w : H →* P, ∃ w' : B →* P, w = w'.comp b) (w : G →* P) :
    ∃ w' : B →* P, w = w'.comp a := by
  have : Finite (G →* P) := finite_homs hG
  have : Finite (H →* P) := finite_homs hH
  have hbij : Function.Bijective fun w' : B →* P => w'.comp b :=
    ⟨fun x y hxy => (MonoidHom.cancel_right hb).mp hxy, fun w => (hf w).imp fun _ h => h.symm⟩
  have hinj : Function.Injective fun w' : B →* P => w'.comp a :=
    fun x y hxy => (MonoidHom.cancel_right ha).mp hxy
  have hcard : Nat.card (B →* P) = Nat.card (G →* P) :=
    (Nat.card_congr (Equiv.ofBijective _ hbij)).trans (card_hom_eq hG hH hq P).symm
  obtain ⟨w', hw'⟩ := ((Nat.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩).2 w
  exact ⟨w', hw'.symm⟩

/-- The sign character of a proper signature is not trivial. -/
theorem real_sign_surjective (σ : NECSignature) (hσ : σ.IsProper) : ∃ y, σ.sign y = -1 := by
  obtain ⟨-, -, h1, h2⟩ := hσ
  cases ho : σ.orientable with
  | true =>
    have hpos : 0 < σ.cycles.length := List.length_pos_iff.mpr (h1 ho)
    exact ⟨PresentedGroup.of (NECGen.c ⟨0, hpos⟩ 0), by
      simp [NECSignature.sign, NECSignature.signGen]⟩
  | false =>
    exact ⟨PresentedGroup.of (NECGen.d ho ⟨0, h2 ho⟩), by
      simp [NECSignature.sign, NECSignature.signGen]⟩

/-! ### The main argument -/

/-- Theorem A(1), (2), up to the last input: `Λ` is an NEC group, and the isomorphism `φ` of the
completions matches the closures of the orientation-preserving subgroups. -/
theorem real_main (h71 : SurfaceGroupsRigid) (hS : SurfaceSubgroupInput) (hR : RealizationInput)
    (σ : NECSignature) (hσ : σ.IsProper) (hχ : σ.chi < 0) (Λ : Type) [Group Λ] (hΛ : Group.FG Λ)
    (hrf : Group.ResiduallyFinite Λ) (φ : Completion Λ ≃ₜ* Completion (NECGroup σ)) :
    ∃ (σ' : NECSignature) (E : Λ ≃* NECGroup σ'), σ'.IsProper ∧ σ'.chi < 0 ∧
      φ '' closure (toCompletion Λ '' (σ'.sign.ker.comap E.toMonoidHom : Set Λ)) =
        closure (toCompletion (NECGroup σ) '' (σ.sign.ker : Set (NECGroup σ))) ∧
      SameFiniteQuotients σ'.sign.ker σ.sign.ker := by
  have hΓ := necGroup_fg σ
  obtain ⟨g, S, hSn, eS, hg, hSf, hfaith, hsign⟩ := hS σ hσ hχ
  obtain ⟨D, _, _, q, hq, hqS, hqw⟩ := real_deck hΓ S Heis3
  obtain ⟨p, hp, hT'⟩ := transport_proof φ q hq
  have hT := fun B => (hT' B).2
  have hBn : (S.map q).Normal := hSn.map q hq
  obtain ⟨B, hBS⟩ : ∃ B : Subgroup D, B = S.map q := ⟨_, rfl⟩
  rw [← hBS] at hBn
  obtain rfl : S = B.comap q := by
    rw [hBS, Subgroup.comap_map_eq_self hqS]
  clear hBS
  -- the subgroup `H` of `Λ`
  have := hΛ
  have := hrf
  have hHf : (B.comap p).FiniteIndex := by
    have : B.FiniteIndex := inferInstance
    refine ⟨?_⟩
    rw [Subgroup.index_comap_of_surjective _ hp]
    exact this.index_ne_zero
  have hHfg : Group.FG (B.comap p) := Subgroup.fg_of_index_ne_zero _
  have := hΓ
  have hSfg : Group.FG (B.comap q) := Subgroup.fg_of_index_ne_zero _
  obtain ⟨eH⟩ : Nonempty (B.comap p ≃* SurfaceGroup g) :=
    h71 g hg _ hHfg inferInstance ((hT B).trans (SameFiniteQuotients.of_mulEquiv eS))
  -- homomorphisms to the Heisenberg group factor through `B`
  have hpB : Function.Surjective (p.subgroupComap B) :=
    p.subgroupComap_surjective B hp
  have hqB : Function.Surjective (q.subgroupComap B) :=
    q.subgroupComap_surjective B hq
  have hfS : ∀ w : B.comap q →* Heis3, ∃ w' : B →* Heis3, w = w'.comp (q.subgroupComap B) :=
    fun w => real_factor _ hqB w fun x hx => hqw w x (congrArg Subtype.val hx)
  have hfH : ∀ w : B.comap p →* Heis3, ∃ w' : B →* Heis3, w = w'.comp (p.subgroupComap B) :=
    real_factor_transfer hHfg hSfg (hT B) _ hpB _ hqB hfS
  -- the orientation is read in the finite quotient
  have hrev : ∀ (x : Λ) (y : NECGroup σ), p x = q y →
      (ReversesOrientation (realConj _ eH x) ↔ ReversesOrientation (realConj _ eS y)) := by
    intro x y hxy
    refine orient_transfer ((p.subgroupComap B).comp eH.symm.toMonoidHom)
      ((q.subgroupComap B).comp eS.symm.toMonoidHom) (hpB.comp eH.symm.surjective)
      (hqB.comp eS.symm.surjective) ?_ ?_ _ _ (MulAut.conjNormal (p x)) ?_ ?_
    · intro w
      obtain ⟨w', hw'⟩ := hfH (w.comp eH.toMonoidHom)
      refine ⟨w', MonoidHom.ext fun t => ?_⟩
      simpa using DFunLike.congr_fun hw' (eH.symm t)
    · intro w
      obtain ⟨w', hw'⟩ := hfS (w.comp eS.toMonoidHom)
      refine ⟨w', MonoidHom.ext fun t => ?_⟩
      simpa using DFunLike.congr_fun hw' (eS.symm t)
    · intro t
      obtain ⟨h, rfl⟩ := eH.surjective t
      rw [realConj_apply]
      simpa using real_comap_conj p B x h
    · intro t
      obtain ⟨h, rfl⟩ := eS.surjective t
      rw [realConj_apply, hxy]
      simpa using real_comap_conj q B y h
  have hsign' : ∀ y, σ.sign y = -1 ↔ ReversesOrientation (realConj _ eS y) := hsign
  -- the outer action of `Λ` on `H`
  let Q : Type := Λ ⧸ B.comap p
  let A : Q → MulAut (SurfaceGroup g) := fun r => realConj _ eH r.out
  have hout : ∀ r : Q, ((r.out : Λ) : Q) = r := fun r => QuotientGroup.out_eq' r
  have hA : ∀ x : Λ, ∃ s, ∀ t, A (x : Q) t = s * realConj _ eH x t * s⁻¹ :=
    fun x => realConj_mk _ eH _ _ (hout x)
  have hArev : ∀ x : Λ, ReversesOrientation (A (x : Q)) ↔ ReversesOrientation (realConj _ eH x) :=
    fun x => real_reverses_congr _ _ (hA x)
  have hAmul : ∀ r r' : Q, ∃ s : SurfaceGroup g, ∀ x, A r (A r' x) = s * A (r * r') x * s⁻¹ := by
    intro r r'
    obtain ⟨s, hs⟩ := realConj_mk _ eH (r.out * r'.out) (r * r').out
      (by rw [hout, QuotientGroup.mk_mul, hout, hout])
    exact ⟨s, fun x => by rw [← hs x, realConj_mul]⟩
  have hAfaith : ∀ r : Q, (∃ s : SurfaceGroup g, ∀ x, A r x = s * x * s⁻¹) → r = 1 := by
    rintro r ⟨s, hs⟩
    obtain ⟨y, hy⟩ := hq (p r.out)
    have hyS : y ∈ B.comap q := by
      refine hfaith y fun u => ?_
      obtain ⟨u', rfl⟩ := orient_char_factor _ hfS u
      ext t
      obtain ⟨h, hh⟩ := hpB (q.subgroupComap B t)
      have h1 : (u'.comp (p.subgroupComap B)) (MulAut.conjNormal r.out h) =
          (u'.comp (p.subgroupComap B)) h := by
        have h2 := hs (eH h)
        rw [show A r (eH h) = eH (MulAut.conjNormal r.out h) from realConj_apply _ eH _ h] at h2
        have h3 := congrArg ((u'.comp (p.subgroupComap B)).comp eH.symm.toMonoidHom) h2
        rw [map_mul, map_mul, map_inv, mul_comm (((u'.comp (p.subgroupComap B)).comp
          eH.symm.toMonoidHom) s), mul_assoc, mul_inv_cancel, mul_one] at h3
        simpa using h3
      have h4 : p.subgroupComap B (MulAut.conjNormal r.out h) =
          q.subgroupComap B (MulAut.conjNormal y t) := by
        rw [real_comap_conj p B, real_comap_conj q B, hh, hy]
      change u' (q.subgroupComap B (MulAut.conjNormal y t)) = u' (q.subgroupComap B t)
      rw [← h4, ← hh]
      exact h1
    have hrB : r.out ∈ B.comap p := by
      rw [Subgroup.mem_comap, ← hy]
      exact hyS
    rw [← hout r]
    exact (QuotientGroup.eq_one_iff _).mpr hrB
  have hAex : ∃ r : Q, ReversesOrientation (A r) := by
    obtain ⟨y, hy⟩ := real_sign_surjective σ hσ
    obtain ⟨x, hx⟩ := hp (q y)
    exact ⟨x, (hArev x).mpr ((hrev x y hx).mpr ((hsign' y).mp hy))⟩
  obtain ⟨σ', i, pr, hσ', hχ', hi, hpr, hrange, hact, hsgn⟩ := hR g hg Q A hAmul hAfaith hAex
  -- uniqueness of the extension
  obtain ⟨E, -, hE⟩ := lemma_8_2_proof (surfaceGroup_center g hg)
    ((B.comap p).subtype.comp eH.symm.toMonoidHom) (QuotientGroup.mk' (B.comap p))
    ((B.comap p).subtype_injective.comp eH.symm.injective) (QuotientGroup.mk'_surjective _)
    (by
      rw [QuotientGroup.ker_mk', MonoidHom.range_comp, MonoidHom.range_eq_top.mpr eH.symm.surjective,
        ← MonoidHom.range_eq_map, Subgroup.range_subtype])
    i pr hi hpr hrange
    (by
      intro x y hxy
      obtain ⟨s₁, h₁⟩ := hact y
      obtain ⟨s₂, h₂⟩ := hA x
      refine ⟨s₁ * s₂, fun t t' ht => ?_⟩
      have ht' : t' = realConj _ eH x t := by
        obtain ⟨h, rfl⟩ := eH.surjective t
        obtain ⟨h', rfl⟩ := eH.surjective t'
        rw [realConj_apply]
        congr 1
        ext
        simpa [MulAut.conjNormal_apply] using ht
      rw [h₁ t, ← hxy, ht']
      congr 1
      rw [show A (QuotientGroup.mk' (B.comap p) x) t = s₂ * realConj _ eH x t * s₂⁻¹ from h₂ t]
      group)
  refine ⟨σ', E, hσ', hχ', ?_⟩
  -- the orientation-preserving subgroups
  have hsE : ∀ (x : Λ) (y : NECGroup σ), p x = q y → (σ'.sign (E x) = 1 ↔ σ.sign y = 1) := by
    intro x y hxy
    have h1 : σ'.sign (E x) = -1 ↔ σ.sign y = -1 := by
      rw [hsgn (E x), hE x, hsign' y, ← hrev x y hxy]
      exact hArev x
    have hu : ∀ a b : ℤˣ, (a = -1 ↔ b = -1) → (a = 1 ↔ b = 1) := by decide
    exact hu _ _ h1
  have hqker : q.ker ≤ σ.sign.ker := by
    intro y hy
    have hyS : y ∈ B.comap q := by
      rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp hy]
      exact B.one_mem
    have hn : σ.sign y ≠ -1 := fun h =>
      real_not_reverses_inner hg _ ⟨_, realConj_mem _ eS ⟨y, hyS⟩⟩ ((hsign' y).mp h)
    exact (Int.units_eq_one_or _).resolve_right hn
  have hcq : (σ.sign.ker.map q).comap q = σ.sign.ker := Subgroup.comap_map_eq_self hqker
  have hcp : (σ.sign.ker.map q).comap p = σ'.sign.ker.comap E.toMonoidHom := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact (hsE x y hyx.symm).mpr hy
    · intro hx
      obtain ⟨y, hy⟩ := hq (p x)
      exact ⟨y, (hsE x y hy.symm).mp hx, hy⟩
  obtain ⟨h1, h2⟩ := hT' (σ.sign.ker.map q)
  rw [hcp, hcq] at h1
  refine ⟨h1, SameFiniteQuotients.trans ?_ (h2.trans
    (SameFiniteQuotients.of_mulEquiv (MulEquiv.subgroupCongr hcq)))⟩
  have hmap : ((σ.sign.ker.map q).comap p).map E.toMonoidHom = σ'.sign.ker := by
    rw [hcp]
    exact Subgroup.map_comap_eq_self_of_surjective E.surjective _
  exact SameFiniteQuotients.of_mulEquiv
    ((E.subgroupMap ((σ.sign.ker.map q).comap p)).trans (MulEquiv.subgroupCongr hmap)).symm

end NECRigidity
