-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Field.Rat
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import NECRigidity.Defs.Surface

/-!
# The center of a surface group

A surface group of genus at least `2` has trivial center. The group splits as an amalgamated product
of two free groups over an infinite cyclic group: the first handle on one side, the other handles on
the other side. By the normal form theorem a central element lies in the amalgamated subgroup, that
is, it is a power of the boundary word. An action on the rational line by affine maps shows that no
nontrivial power of the boundary word commutes with the generator `a_0`.
-/

@[expose] public section

namespace NECRigidity

open Monoid

section Amalgam

variable {ι : Type*} {G : ι → Type*} {H : Type*} [∀ i, Group (G i)] [Group H] {φ : ∀ i, H →* G i}

/-- The list `L` of letters is reduced: no letter lies in the amalgamated subgroup, and adjacent
letters come from different factors. -/
def cent_Red (φ : ∀ i, H →* G i) (L : List (Σ i, G i)) : Prop :=
  (∀ l ∈ L, l.2 ∉ (φ l.1).range) ∧ L.IsChain fun l l' => l.1 ≠ l'.1

/-- The product in the amalgamated product of a list of letters. -/
def cent_val (φ : ∀ i, H →* G i) (L : List (Σ i, G i)) : PushoutI φ :=
  (L.map fun l => PushoutI.of l.1 l.2).prod

theorem cent_exists_normalWord (d : PushoutI.NormalWord.Transversal φ) {L : List (Σ i, G i)}
    (hL : cent_Red φ L) (h : H) :
    ∃ w : PushoutI.NormalWord d, w.prod = PushoutI.base φ h * cent_val φ L ∧
      w.toList.map Sigma.fst = L.map Sigma.fst := by
  let v : CoprodI.Word G := ⟨L, fun l hl h1 => hL.1 l hl (h1 ▸ one_mem _), hL.2⟩
  have hv : PushoutI.Reduced φ v := hL.1
  obtain ⟨w, hw, hw'⟩ := hv.exists_normalWord_prod_eq d
  refine ⟨h • w, ?_, hw'⟩
  rw [PushoutI.NormalWord.prod_base_smul, hw, CoprodI.Word.prod, map_list_prod, List.map_map]
  rfl

/-- The sequence of factors of a reduced expression depends only on the element. -/
theorem cent_shape_unique (hφ : ∀ i, Function.Injective (φ i)) {L L' : List (Σ i, G i)}
    (hL : cent_Red φ L) (hL' : cent_Red φ L') {h h' : H}
    (e : PushoutI.base φ h * cent_val φ L = PushoutI.base φ h' * cent_val φ L') :
    L.map Sigma.fst = L'.map Sigma.fst := by
  obtain ⟨d⟩ := PushoutI.NormalWord.transversal_nonempty φ hφ
  obtain ⟨w, hw, hs⟩ := cent_exists_normalWord d hL h
  obtain ⟨w', hw', hs'⟩ := cent_exists_normalWord d hL' h'
  rw [← hs, ← hs', PushoutI.NormalWord.prod_injective (hw.trans (e.trans hw'.symm))]

theorem cent_exists_red (hφ : ∀ i, Function.Injective (φ i)) (z : PushoutI φ) :
    ∃ (h : H) (L : List (Σ i, G i)), cent_Red φ L ∧ z = PushoutI.base φ h * cent_val φ L := by
  classical
  obtain ⟨d⟩ := PushoutI.NormalWord.transversal_nonempty φ hφ
  obtain ⟨w, rfl⟩ := (PushoutI.NormalWord.equiv (d := d)).symm.surjective z
  refine ⟨w.head, w.toList, ⟨fun l hl hr => w.ne_one l hl ?_, w.chain_ne⟩, ?_⟩
  · have hs := w.normalized l.1 l.2 hl
    have key := @(d.compl l.1).1 (⟨l.2, hr⟩, ⟨1, d.one_mem l.1⟩) (1, ⟨l.2, hs⟩) (by simp)
    simpa using (congrArg (fun p => (p.2 : G l.1)) key).symm
  · change PushoutI.base φ w.head * PushoutI.ofCoprodI w.toWord.prod = _
    rw [CoprodI.Word.prod, map_list_prod, List.map_map]
    rfl

/-- A central element of an amalgamated product lies in the amalgamated subgroup, if this subgroup
is proper in each factor. -/
theorem cent_center_le_base [Nontrivial ι] (hφ : ∀ i, Function.Injective (φ i))
    (hne : ∀ i, ∃ x, x ∉ (φ i).range) {z : PushoutI φ} (hz : ∀ y, y * z = z * y) :
    z ∈ (PushoutI.base φ).range := by
  obtain ⟨h, L, hL, rfl⟩ := cent_exists_red hφ z
  rcases L with - | ⟨⟨i, g⟩, L⟩
  · exact ⟨h, by simp [cent_val]⟩
  exfalso
  have hg : g ∉ (φ i).range := hL.1 ⟨i, g⟩ (by simp)
  have hb : ∀ k, PushoutI.base φ h = PushoutI.of k (φ k h) :=
    fun k => (PushoutI.of_apply_eq_base φ k h).symm
  by_cases hj : (((⟨i, g⟩ : Σ i, G i) :: L).getLast (by simp)).1 = i
  · obtain ⟨k, hk⟩ := exists_ne i
    obtain ⟨x, hx⟩ := hne k
    have h1 : cent_Red φ (⟨k, x * φ k h⟩ :: ⟨i, g⟩ :: L) := by
      refine ⟨?_, List.isChain_cons_cons.2 ⟨hk, hL.2⟩⟩
      intro l hl
      rcases List.mem_cons.1 hl with rfl | hl
      · exact fun hr => hx ((Subgroup.mul_mem_cancel_right _ (MonoidHom.mem_range.2 ⟨h, rfl⟩)).1 hr)
      · exact hL.1 l hl
    have h2 : cent_Red φ ((⟨i, g⟩ :: L) ++ [⟨k, x⟩]) := by
      refine ⟨?_, List.isChain_append.2 ⟨hL.2, by simp, ?_⟩⟩
      · intro l hl
        rcases List.mem_append.1 hl with hl | hl
        · exact hL.1 l hl
        · rw [List.mem_singleton.1 hl]; exact hx
      · intro l hl l' hl'
        rw [List.getLast?_eq_getLast_of_ne_nil (by simp), Option.mem_some_iff] at hl
        simp only [List.head?_cons, Option.mem_some_iff] at hl'
        subst hl hl'
        rw [hj]
        exact hk.symm
    have := cent_shape_unique hφ h1 h2 (h := 1) (h' := h) (by
      have := hz (PushoutI.of k x)
      simp only [cent_val, List.map_cons, List.prod_cons, List.map_append, List.prod_append,
        List.map_nil, List.prod_nil, mul_one, map_one, one_mul, map_mul] at this ⊢
      rw [← hb k]
      simpa only [mul_assoc] using this)
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at this
    exact hk this.1
  · have hx : (φ i h * g)⁻¹ ∉ (φ i).range := fun hr =>
      hg ((Subgroup.mul_mem_cancel_left _ (MonoidHom.mem_range.2 ⟨h, rfl⟩)).1
        ((Subgroup.inv_mem_iff _).1 hr))
    have h1 : cent_Red φ L := ⟨fun l hl => hL.1 l (List.mem_cons_of_mem _ hl), hL.2.tail⟩
    have h2 : cent_Red φ ((⟨i, g⟩ :: L) ++ [⟨i, (φ i h * g)⁻¹⟩]) := by
      refine ⟨?_, List.isChain_append.2 ⟨hL.2, by simp, ?_⟩⟩
      · intro l hl
        rcases List.mem_append.1 hl with hl | hl
        · exact hL.1 l hl
        · rw [List.mem_singleton.1 hl]; exact hx
      · intro l hl l' hl'
        rw [List.getLast?_eq_getLast_of_ne_nil (by simp), Option.mem_some_iff] at hl
        simp only [List.head?_cons, Option.mem_some_iff] at hl'
        subst hl hl'
        exact hj
    have := cent_shape_unique hφ h1 h2 (h := 1) (h' := h) (by
      have := hz (PushoutI.of i (φ i h * g)⁻¹)
      simp only [cent_val, List.map_cons, List.prod_cons, List.map_append, List.prod_append,
        List.map_nil, List.prod_nil, mul_one, map_one, one_mul] at this ⊢
      rw [← mul_assoc (PushoutI.base φ h), ← this, hb i, map_inv, map_mul,
        ← mul_assoc (PushoutI.of i (φ i h)), inv_mul_cancel_left])
    have := congrArg List.length this
    simp only [List.length_map, List.length_append, List.length_cons, List.length_nil] at this
    omega

end Amalgam

section FreeGroups

/-- The product of commutators `∏ a_i b_i a_i⁻¹ b_i⁻¹` in the free group. -/
def cent_rel (k : ℕ) : FreeGroup (SurfaceGen k) :=
  (List.ofFn fun i : Fin k =>
    FreeGroup.of (SurfaceGen.a i) * FreeGroup.of (SurfaceGen.b i) *
      (FreeGroup.of (SurfaceGen.a i))⁻¹ * (FreeGroup.of (SurfaceGen.b i))⁻¹).prod

/-- The images of the generators under the action on the rational line: `a_0` acts by `x ↦ 2 x`,
`b_0` acts by `x ↦ x + 1`, and the other generators act trivially. -/
def cent_actGen (k : ℕ) : SurfaceGen (k + 1) → Equiv.Perm ℚ
  | .a i => if i = 0 then Equiv.mulLeft₀ 2 two_ne_zero else 1
  | .b i => if i = 0 then Equiv.addRight 1 else 1

theorem cent_act_rel (k : ℕ) :
    FreeGroup.lift (cent_actGen k) (cent_rel (k + 1)) = Equiv.addRight 1 := by
  have h : FreeGroup.lift (cent_actGen k) (cent_rel (k + 1)) =
      Equiv.mulLeft₀ 2 two_ne_zero * Equiv.addRight 1 * (Equiv.mulLeft₀ 2 two_ne_zero)⁻¹ *
        (Equiv.addRight 1)⁻¹ := by
    rw [cent_rel, List.ofFn_succ, List.prod_cons, map_mul, map_list_prod, List.map_ofFn,
      List.prod_eq_one (l := List.ofFn _), mul_one]
    · simp [cent_actGen]
    · simp [List.mem_ofFn, cent_actGen, Fin.succ_ne_zero]
  rw [h]
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.addRight_symm, Equiv.coe_addRight,
    Equiv.mulLeft₀_symm_apply, Equiv.mulLeft₀_apply]
  ring

theorem cent_shift_zpow (n : ℤ) (x : ℚ) :
    ((Equiv.addRight 1 : Equiv.Perm ℚ) ^ n) x = x + n := by
  induction n generalizing x with
  | zero => simp
  | succ k ih => rw [zpow_add_one, Equiv.Perm.mul_apply, ih, Equiv.coe_addRight]; push_cast; ring
  | pred k ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, Equiv.Perm.inv_def, Equiv.addRight_symm,
      Equiv.coe_addRight]
    push_cast
    ring

/-- No nontrivial power of the product of commutators commutes with `a_0`. -/
theorem cent_rel_zpow_comm (k : ℕ) (n : ℤ)
    (h : cent_rel (k + 1) ^ n * FreeGroup.of (SurfaceGen.a 0) =
      FreeGroup.of (SurfaceGen.a 0) * cent_rel (k + 1) ^ n) : n = 0 := by
  have h1 := congrArg (fun w => FreeGroup.lift (cent_actGen k) w 0) h
  simp only [map_mul, map_zpow, cent_act_rel, FreeGroup.lift_apply_of, cent_actGen, ite_true,
    Equiv.Perm.mul_apply, cent_shift_zpow, Equiv.mulLeft₀_apply, mul_zero, zero_add] at h1
  have h2 : (n : ℚ) = 0 := by linarith
  exact_mod_cast h2

end FreeGroups

section Splitting

/-- The number of handles on each side of the splitting, minus one. -/
def cent_num (m : ℕ) : Bool → ℕ
  | false => 0
  | true => m

/-- The exponent of the boundary word on each side of the splitting. -/
def cent_sgn : Bool → ℤ
  | false => 1
  | true => -1

theorem cent_sgn_ne_zero (s : Bool) : cent_sgn s ≠ 0 := by cases s <;> simp [cent_sgn]

/-- The inclusions of the infinite cyclic group into the two free factors. -/
def cent_phi (m : ℕ) (s : Bool) :
    Multiplicative ℤ →* FreeGroup (SurfaceGen (cent_num m s + 1)) :=
  zpowersHom _ (cent_rel (cent_num m s + 1) ^ cent_sgn s)

theorem cent_phi_apply (m : ℕ) (s : Bool) (t : Multiplicative ℤ) :
    cent_phi m s t = cent_rel (cent_num m s + 1) ^ (cent_sgn s * t.toAdd) := by
  rw [cent_phi, zpowersHom_apply, zpow_mul]

theorem cent_phi_comm (m : ℕ) (s : Bool) (t : Multiplicative ℤ)
    (h : cent_phi m s t * FreeGroup.of (SurfaceGen.a 0) =
      FreeGroup.of (SurfaceGen.a 0) * cent_phi m s t) : t = 1 := by
  rw [cent_phi_apply] at h
  exact toAdd_eq_zero.1
    ((mul_eq_zero.1 (cent_rel_zpow_comm _ _ h)).resolve_left (cent_sgn_ne_zero s))

theorem cent_phi_injective (m : ℕ) (s : Bool) : Function.Injective (cent_phi m s) :=
  (injective_iff_map_eq_one _).2 fun t ht => cent_phi_comm m s t (by rw [ht, one_mul, mul_one])

theorem cent_phi_proper (m : ℕ) (s : Bool) : ∃ x, x ∉ (cent_phi m s).range := by
  refine ⟨FreeGroup.of (SurfaceGen.a 0), ?_⟩
  rintro ⟨t, ht⟩
  have h1 : t = 1 := cent_phi_comm m s t (by rw [ht])
  rw [h1, map_one] at ht
  exact FreeGroup.of_ne_one _ ht.symm

theorem cent_pushout_center (m : ℕ) {z : PushoutI (cent_phi m)} (hz : ∀ y, y * z = z * y) :
    z = 1 := by
  obtain ⟨t, rfl⟩ := cent_center_le_base (cent_phi_injective m) (cent_phi_proper m) hz
  have h := hz (PushoutI.of true (FreeGroup.of (SurfaceGen.a 0)))
  rw [← PushoutI.of_apply_eq_base (cent_phi m) true, ← map_mul, ← map_mul] at h
  rw [cent_phi_comm m true t (PushoutI.of_injective (cent_phi_injective m) true h).symm, map_one]

/-- The inclusions of the generators of the two sides. -/
def cent_incl (m : ℕ) : (s : Bool) → SurfaceGen (cent_num m s + 1) → SurfaceGen (m + 2)
  | false, .a _ => .a 0
  | false, .b _ => .b 0
  | true, .a i => .a (Fin.succ i)
  | true, .b i => .b (Fin.succ i)

theorem cent_lift_ofFn {K : Type*} [Group K] (k : ℕ) (f : SurfaceGen k → K) :
    FreeGroup.lift f (cent_rel k) =
      (List.ofFn fun i : Fin k => f (.a i) * f (.b i) * (f (.a i))⁻¹ * (f (.b i))⁻¹).prod := by
  rw [cent_rel, map_list_prod, List.map_ofFn]
  congr 2
  funext i
  simp only [Function.comp_apply, map_mul, map_inv, FreeGroup.lift_apply_of]

theorem cent_lift_rel {K : Type*} [Group K] (m : ℕ) (f : SurfaceGen (m + 2) → K) :
    FreeGroup.lift f (cent_rel (m + 2)) =
      FreeGroup.lift (f ∘ cent_incl m false) (cent_rel (cent_num m false + 1)) *
        FreeGroup.lift (f ∘ cent_incl m true) (cent_rel (cent_num m true + 1)) := by
  have key : ∀ u : Fin 1 → K, u 0 = (List.ofFn u).prod := fun u => by simp
  rw [cent_lift_ofFn, cent_lift_ofFn, cent_lift_ofFn, List.ofFn_succ, List.prod_cons]
  exact congrArg₂ (· * ·) (key fun _ => f (.a 0) * f (.b 0) * (f (.a 0))⁻¹ * (f (.b 0))⁻¹) rfl

/-- The generators of the surface group, in the amalgamated product. -/
def cent_toGen (m : ℕ) : SurfaceGen (m + 2) → PushoutI (cent_phi m)
  | .a i => Fin.cases (PushoutI.of false (FreeGroup.of (.a 0)))
      (fun j : Fin (m + 1) => PushoutI.of true (FreeGroup.of (.a j))) i
  | .b i => Fin.cases (PushoutI.of false (FreeGroup.of (.b 0)))
      (fun j : Fin (m + 1) => PushoutI.of true (FreeGroup.of (.b j))) i

theorem cent_toGen_incl (m : ℕ) (s : Bool) (x : SurfaceGen (cent_num m s + 1)) :
    cent_toGen m (cent_incl m s x) = PushoutI.of s (FreeGroup.of x) := by
  cases s
  · rcases x with i | i
    · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
      rfl
    · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
      rfl
  · rcases x with i | i <;> rfl

theorem cent_lift_toGen (m : ℕ) (s : Bool) :
    FreeGroup.lift (cent_toGen m ∘ cent_incl m s) = PushoutI.of (φ := cent_phi m) s := by
  ext x
  simp [cent_toGen_incl]

theorem cent_of_rel (m : ℕ) (s : Bool) :
    PushoutI.of (φ := cent_phi m) s (cent_rel (cent_num m s + 1)) =
      PushoutI.base (cent_phi m) (Multiplicative.ofAdd (cent_sgn s)) := by
  rw [← PushoutI.of_apply_eq_base (cent_phi m) s, cent_phi_apply]
  congr 1
  cases s <;> simp [cent_sgn]

theorem cent_toGen_rel (m : ℕ) : FreeGroup.lift (cent_toGen m) (cent_rel (m + 2)) = 1 := by
  rw [cent_lift_rel, cent_lift_toGen, cent_lift_toGen, cent_of_rel, cent_of_rel, ← map_mul,
    ← ofAdd_add]
  simp [cent_sgn]

/-- The map from the surface group to the amalgamated product. -/
def cent_toPushout (m : ℕ) : SurfaceGroup (m + 2) →* PushoutI (cent_phi m) :=
  PresentedGroup.toGroup (f := cent_toGen m) fun r hr => by
    rw [Set.mem_singleton_iff.1 hr]
    exact cent_toGen_rel m

/-- The maps from the two free factors to the surface group. -/
def cent_fromFactor (m : ℕ) (s : Bool) :
    FreeGroup (SurfaceGen (cent_num m s + 1)) →* SurfaceGroup (m + 2) :=
  FreeGroup.lift (PresentedGroup.of ∘ cent_incl m s)

theorem cent_fromFactor_rel (m : ℕ) :
    cent_fromFactor m false (cent_rel (cent_num m false + 1)) *
      cent_fromFactor m true (cent_rel (cent_num m true + 1)) = 1 := by
  rw [cent_fromFactor, cent_fromFactor, ← cent_lift_rel]
  have h : FreeGroup.lift (PresentedGroup.of (rels := {cent_rel (m + 2)})) =
      PresentedGroup.mk {cent_rel (m + 2)} := by
    ext x
    simp [PresentedGroup.of]
  exact (DFunLike.congr_fun h _).trans (PresentedGroup.one_of_mem (Set.mem_singleton _))

/-- The map from the amalgamated product to the surface group. -/
def cent_fromPushout (m : ℕ) : PushoutI (cent_phi m) →* SurfaceGroup (m + 2) :=
  PushoutI.lift (cent_fromFactor m)
    (zpowersHom _ (cent_fromFactor m false (cent_rel (cent_num m false + 1)))) fun s => by
      ext
      cases s
      · simp [cent_phi, cent_sgn]
      · simp [cent_phi, cent_sgn, ← eq_inv_of_mul_eq_one_left (cent_fromFactor_rel m)]

/-- The splitting of the surface group as an amalgamated product of two free groups. -/
def cent_splitting (m : ℕ) : SurfaceGroup (m + 2) ≃* PushoutI (cent_phi m) :=
  MonoidHom.toMulEquiv (cent_toPushout m) (cent_fromPushout m)
    (by
      refine PresentedGroup.ext fun x => ?_
      have key : ∀ s y, cent_fromPushout m (cent_toPushout m (PresentedGroup.of (cent_incl m s y))) =
          PresentedGroup.of (cent_incl m s y) := by
        intro s y
        rw [cent_toPushout, PresentedGroup.toGroup.of, cent_toGen_incl, cent_fromPushout,
          PushoutI.lift_of, cent_fromFactor, FreeGroup.lift_apply_of]
        rfl
      rcases x with i | i
      · induction i using Fin.cases with
        | zero => exact key false (.a 0)
        | succ j => exact key true (.a j)
      · induction i using Fin.cases with
        | zero => exact key false (.b 0)
        | succ j => exact key true (.b j))
    (by
      refine PushoutI.hom_ext_nonempty fun s => FreeGroup.ext_hom _ _ fun y => ?_
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
      rw [cent_fromPushout, PushoutI.lift_of, cent_fromFactor, FreeGroup.lift_apply_of,
        Function.comp_apply, cent_toPushout, PresentedGroup.toGroup.of, cent_toGen_incl])

end Splitting

/-- A surface group of genus at least `2` has trivial center. -/
theorem surfaceGroup_center (g : ℕ) (hg : 2 ≤ g) : Subgroup.center (SurfaceGroup g) = ⊥ := by
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 2 := ⟨g - 2, by omega⟩
  refine (Subgroup.eq_bot_iff_forall _).2 fun z hz => ?_
  refine (map_eq_one_iff _ (cent_splitting m).injective).1 (cent_pushout_center m fun y => ?_)
  obtain ⟨x, rfl⟩ := (cent_splitting m).surjective y
  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 hz x]

theorem prop_8_3_center_proof (g : ℕ) (hg : 2 ≤ g) : Subgroup.center (SurfaceGroup g) = ⊥ :=
  surfaceGroup_center g hg

end NECRigidity
