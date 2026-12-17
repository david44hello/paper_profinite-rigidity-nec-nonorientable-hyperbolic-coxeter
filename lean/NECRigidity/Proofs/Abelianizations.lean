-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.Tactic.Abel
public import NECRigidity.Defs.Signature

/-!
# Abelianizations of some presented groups

`abel_equiv` computes the abelianization of a presented group from a map `f` of the generators to an
additive commutative group `A`: it is `A` if `f` kills the relators, the images of the generators
generate `A`, and some homomorphism from `A` back to the abelianization takes each `f a` to the
class of `a`. `abel_nec_iff` writes the relators of `NECGroup σ` in additive form.
-/

@[expose] public section

namespace NECRigidity

open Multiplicative (ofAdd)

/-! ## The abelianization of a presented group -/

/-- The class of a generator in the abelianization, written additively. -/
def abel_gen {α : Type} (rels : Set (FreeGroup α)) (a : α) :
    Additive (Abelianization (PresentedGroup rels)) :=
  Additive.ofMul (Abelianization.of (PresentedGroup.of a))

theorem abel_gen_rel {α : Type} (rels : Set (FreeGroup α)) :
    ∀ r ∈ rels, FreeGroup.lift (fun a => ofAdd (abel_gen rels a)) r = 1 := by
  intro r hr
  have h : FreeGroup.lift (fun a => ofAdd (abel_gen rels a)) =
      (MulEquiv.multiplicativeAdditive _).symm.toMonoidHom.comp
        (Abelianization.of.comp (PresentedGroup.mk rels)) := by
    ext a
    simp only [FreeGroup.lift_apply_of]
    rfl
  refine (DFunLike.congr_fun h r).trans ?_
  change ofAdd (Additive.ofMul (Abelianization.of (PresentedGroup.mk rels r))) = 1
  rw [PresentedGroup.one_of_mem hr, map_one, ofMul_one, ofAdd_zero]

theorem abel_equiv {α A : Type} [AddCommGroup A] (rels : Set (FreeGroup α)) (f : α → A)
    (hf : ∀ r ∈ rels, FreeGroup.lift (fun a => ofAdd (f a)) r = 1)
    (hs : AddSubgroup.closure (Set.range f) = ⊤)
    (g : A →+ Additive (Abelianization (PresentedGroup rels)))
    (hg : ∀ a, g (f a) = abel_gen rels a) :
    Nonempty (Abelianization (PresentedGroup rels) ≃* Multiplicative A) := by
  let φ : Abelianization (PresentedGroup rels) →* Multiplicative A :=
    Abelianization.lift (PresentedGroup.toGroup hf)
  have hφ : ∀ a, φ (Abelianization.of (PresentedGroup.of a)) = ofAdd (f a) := fun a => by
    simp [φ]
  let ψ : Multiplicative A →* Abelianization (PresentedGroup rels) :=
    AddMonoidHom.toMultiplicativeLeft g
  have hψ : ∀ a, ψ (ofAdd (f a)) = Abelianization.of (PresentedGroup.of a) := fun a =>
    congrArg Additive.toMul (hg a)
  have h1 : ψ.comp φ = MonoidHom.id _ := by
    refine Abelianization.hom_ext _ _ (PresentedGroup.ext fun a => ?_)
    simp [hφ, hψ]
  have h2 : (MonoidHom.toAdditiveRight (φ.comp ψ)) = AddMonoidHom.id A := by
    refine AddMonoidHom.eq_of_eqOn_dense hs ?_
    rintro _ ⟨a, rfl⟩
    exact congrArg Multiplicative.toAdd ((congrArg φ (hψ a)).trans (hφ a))
  refine ⟨MonoidHom.toMulEquiv φ ψ h1 (MonoidHom.ext fun y => ?_)⟩
  exact congrArg ofAdd (DFunLike.congr_fun h2 y.toAdd)

/-! ## Homomorphisms from `ℤ/n` and from `(ℤ/2)^ι`, and generators -/

/-- The homomorphism `ℤ/n → C` that takes `1` to `v`, where `n v = 0`. -/
def abel_zmodHom {C : Type} [AddCommGroup C] (n : ℕ) (v : C) (hv : n • v = 0) : ZMod n →+ C :=
  ZMod.lift n ⟨zmultiplesHom C v, by simpa using hv⟩

@[simp] theorem abel_zmodHom_one {C : Type} [AddCommGroup C] (n : ℕ) (v : C) (hv : n • v = 0) :
    abel_zmodHom n v hv 1 = v := by
  have := ZMod.lift_coe n ⟨zmultiplesHom C v, by simpa using hv⟩ 1
  simpa [abel_zmodHom] using this

/-- The homomorphism `(ℤ/2)^ι → C` that takes the basis vector `i` to `v i`, where `2 v i = 0`. -/
def abel_piHom {ι C : Type} [Fintype ι] [AddCommGroup C] (v : ι → C) (hv : ∀ i, 2 • v i = 0) :
    (ι → ZMod 2) →+ C :=
  ∑ i, (abel_zmodHom 2 (v i) (hv i)).comp (Pi.evalAddMonoidHom (fun _ => ZMod 2) i)

@[simp] theorem abel_piHom_single {ι C : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup C]
    (v : ι → C) (hv : ∀ i, 2 • v i = 0) (i : ι) : abel_piHom v hv (Pi.single i 1) = v i := by
  rw [abel_piHom, AddMonoidHom.finsetSum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem abel_zmod_zsmul (n : ℕ) (y : ZMod n) : y = (y.cast : ℤ) • (1 : ZMod n) := by
  simp

theorem abel_two_smul {ι : Type} (y : ι → ZMod 2) : 2 • y = 0 := by
  ext i
  simp [show (2 : ZMod 2) = 0 from rfl]

theorem abel_pi_mem {ι : Type} [Fintype ι] [DecidableEq ι] (H : AddSubgroup (ι → ZMod 2))
    (h : ∀ i, Pi.single i 1 ∈ H) (y : ι → ZMod 2) : y ∈ H := by
  rw [← Finset.univ_sum_single y]
  refine H.sum_mem fun i _ => ?_
  have : (Pi.single i (y i) : ι → ZMod 2) =
      ((y i).cast : ℤ) • AddMonoidHom.single (fun _ => ZMod 2) i 1 := by
    rw [← map_zsmul, ← abel_zmod_zsmul]; rfl
  rw [this]
  exact H.zsmul_mem (h i) _

theorem abel_pi_top {α ι : Type} [Fintype ι] [DecidableEq ι] (f : α → ι → ZMod 2)
    (h : ∀ i, ∃ a, f a = Pi.single i 1) : AddSubgroup.closure (Set.range f) = ⊤ :=
  eq_top_iff.2 fun y _ =>
    abel_pi_mem (AddSubgroup.closure (Set.range f)) (fun i => AddSubgroup.subset_closure (h i)) y

theorem abel_prod_mem {B : Type} [AddCommGroup B] (n : ℕ) (H : AddSubgroup (ZMod n × B))
    (h1 : (1, 0) ∈ H) (h2 : ∀ b, (0, b) ∈ H) (y : ZMod n × B) : y ∈ H := by
  have : y = (y.1.cast : ℤ) • (1, 0) + (0, y.2) := by
    ext <;> simp
  rw [this]
  exact H.add_mem (H.zsmul_mem h1 _) (h2 _)

/-! ## The relators of an NEC group, in additive form -/

theorem abel_nec_iff (σ : NECSignature) {A : Type} [AddCommGroup A] (f : NECGen σ → A) (t : A)
    (ht : FreeGroup.lift (fun a => ofAdd (f a)) (surfaceWord σ) = ofAdd t) :
    (∀ r ∈ {w | NECRel σ w}, FreeGroup.lift (fun a => ofAdd (f a)) r = 1) ↔
      (∀ i, σ.cone.get i • f (.x i) = 0) ∧ (∀ j l, 2 • f (.c j l) = 0) ∧
      (∀ j l, (σ.cycles.get j).get l • (f (.c j l.castSucc) + f (.c j l.succ)) = 0) ∧
      (∀ j, f (.c j 0) = f (.c j (Fin.last _))) ∧
      ∑ i, f (.x i) + ∑ j, f (.e j) + t = 0 := by
  have hcone : ∀ i, FreeGroup.lift (fun a => ofAdd (f a))
      (FreeGroup.of (NECGen.x i) ^ σ.cone.get i) = ofAdd (σ.cone.get i • f (.x i)) := by
    intro i; simp [ofAdd_nsmul]
  have hrefl : ∀ j l, FreeGroup.lift (fun a => ofAdd (f a))
      (FreeGroup.of (NECGen.c j l) ^ 2) = ofAdd (2 • f (.c j l)) := by
    intro j l; simp [ofAdd_nsmul]
  have hcorner : ∀ j l, FreeGroup.lift (fun a => ofAdd (f a))
      ((FreeGroup.of (NECGen.c j l.castSucc) * FreeGroup.of (NECGen.c j l.succ)) ^
        (σ.cycles.get j).get l) =
      ofAdd ((σ.cycles.get j).get l • (f (.c j l.castSucc) + f (.c j l.succ))) := by
    intro j l; simp only [map_pow, map_mul, FreeGroup.lift_apply_of, ofAdd_nsmul, ofAdd_add]
  have hconn : ∀ j, FreeGroup.lift (fun a => ofAdd (f a))
      ((FreeGroup.of (NECGen.e j))⁻¹ * FreeGroup.of (NECGen.c j 0) *
        FreeGroup.of (NECGen.e j) * (FreeGroup.of (NECGen.c j (Fin.last _)))⁻¹) =
      ofAdd (f (.c j 0) - f (.c j (Fin.last _))) := by
    intro j
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, ← ofAdd_neg, ← ofAdd_add]
    congr 1; abel
  have hlong : FreeGroup.lift (fun a => ofAdd (f a))
      ((List.ofFn fun i => FreeGroup.of (NECGen.x i)).prod *
      (List.ofFn fun j => FreeGroup.of (NECGen.e j)).prod * surfaceWord σ) =
      ofAdd (∑ i, f (.x i) + ∑ j, f (.e j) + t) := by
    rw [map_mul, map_mul, ht, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn,
      List.prod_ofFn, List.prod_ofFn]
    simp [ofAdd_add, ofAdd_sum]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun j l => ?_, fun j l => ?_, fun j => ?_, ?_⟩
    · exact ofAdd_eq_one.1 ((hcone i).symm.trans (h _ (.cone i)))
    · exact ofAdd_eq_one.1 ((hrefl j l).symm.trans (h _ (.reflection j l)))
    · exact ofAdd_eq_one.1 ((hcorner j l).symm.trans (h _ (.corner j l)))
    · exact sub_eq_zero.1 (ofAdd_eq_one.1 ((hconn j).symm.trans (h _ (.connect j))))
    · exact ofAdd_eq_one.1 (hlong.symm.trans (h _ .long))
  · rintro ⟨h1, h2, h3, h4, h5⟩ r hr
    rcases hr with i | ⟨j, l⟩ | ⟨j, l⟩ | j | _
    · exact (hcone i).trans (ofAdd_eq_one.2 (h1 i))
    · exact (hrefl j l).trans (ofAdd_eq_one.2 (h2 j l))
    · exact (hcorner j l).trans (ofAdd_eq_one.2 (h3 j l))
    · exact (hconn j).trans (ofAdd_eq_one.2 (sub_eq_zero.2 (h4 j)))
    · exact hlong.trans (ofAdd_eq_one.2 h5)

theorem abel_surface_pos (σ : NECSignature) (h : σ.orientable = true) {A : Type} [AddCommGroup A]
    (f : NECGen σ → A) :
    FreeGroup.lift (fun a => ofAdd (f a)) (surfaceWord σ) = ofAdd 0 := by
  rw [surfaceWord, dite_eq_left h, map_list_prod, List.map_ofFn, List.prod_ofFn]
  refine Finset.prod_eq_one fun i _ => ?_
  simp only [Function.comp_apply, map_mul, map_inv]
  rw [mul_right_comm (FreeGroup.lift _ _), mul_inv_cancel, one_mul, mul_inv_cancel]

theorem abel_surface_neg (σ : NECSignature) (h : σ.orientable = false) {A : Type} [AddCommGroup A]
    (f : NECGen σ → A) :
    FreeGroup.lift (fun a => ofAdd (f a)) (surfaceWord σ) = ofAdd (∑ i, 2 • f (.d h i)) := by
  rw [surfaceWord, dite_eq_right (by simp [h]), map_list_prod, List.map_ofFn, List.prod_ofFn]
  simp [ofAdd_sum, ofAdd_nsmul]

/-! ## Section 9.2 -/

theorem sec_9_2_exponent_proof (p q r : ℕ)
    (x : Abelianization (TriangleReflectionGroup p q r)) : x ^ 2 = 1 := by
  have h : (powMonoidHom 2 : Abelianization (TriangleReflectionGroup p q r) →* _) = 1 := by
    refine Abelianization.hom_ext _ _ (PresentedGroup.ext fun i => ?_)
    have hi : (PresentedGroup.of i : TriangleReflectionGroup p q r) ^ 2 = 1 := by
      refine PresentedGroup.one_of_mem (x := FreeGroup.of i ^ 2) ?_
      fin_cases i <;> simp
    simp [← map_pow, hi]
  exact DFunLike.congr_fun h x

theorem sec_9_2_abelianization_proof (p r : ℕ) :
    Nonempty (Abelianization (NECGroup ⟨0, true, [p], [[r]]⟩) ≃*
      Multiplicative (ZMod p × ZMod 2)) := by
  let σ : NECSignature := ⟨0, true, [p], [[r]]⟩
  let f : NECGen σ → ZMod p × ZMod 2 := fun
    | .x _ => (1, 0)
    | .e _ => (-1, 0)
    | .c _ _ => (0, 1)
    | .a _ _ => 0
    | .b _ _ => 0
    | .d _ _ => 0
  have hG := (abel_nec_iff σ (abel_gen {w | NECRel σ w}) 0 (abel_surface_pos σ rfl _)).1
    (abel_gen_rel _)
  obtain ⟨h1, h2, -, h4, h5⟩ := hG
  have h2' : (2 : ZMod 2) = 0 := rfl
  refine abel_equiv {w | NECRel σ w} f ?_ ?_
    (AddMonoidHom.coprod (abel_zmodHom p (abel_gen _ (.x (0 : Fin 1))) (h1 (0 : Fin 1)))
      (abel_zmodHom 2 (abel_gen _ (.c (0 : Fin 1) (0 : Fin 2))) (h2 (0 : Fin 1) (0 : Fin 2)))) ?_
  · refine (abel_nec_iff σ f 0 (abel_surface_pos σ rfl _)).2 ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      have : σ.cone.get i = p := by
        change Fin 1 at i
        fin_cases i; rfl
      rw [this]; simp [f]
    · intro j l; simp [f, h2']
    · intro j l
      have : (1 : ZMod 2) + 1 = 0 := rfl
      simp [f, this]
    · intro j; rfl
    · change ∑ i : Fin 1, ((1, 0) : ZMod p × ZMod 2) + ∑ i : Fin 1, (-1, 0) + 0 = 0
      simp
  · refine eq_top_iff.2 fun y _ => abel_prod_mem p (AddSubgroup.closure (Set.range f)) ?_ ?_ y
    · exact AddSubgroup.subset_closure ⟨.x (0 : Fin 1), rfl⟩
    · intro b
      have : ((0, b) : ZMod p × ZMod 2) = (b.cast : ℤ) • (0, 1) := by ext <;> simp
      rw [this]
      have hc : (0, 1) ∈ AddSubgroup.closure (Set.range f) :=
        AddSubgroup.subset_closure ⟨.c (0 : Fin 1) (0 : Fin 2), rfl⟩
      exact AddSubgroup.zsmul_mem _ hc _
  · rintro (i | j | ⟨j, l⟩ | ⟨h, i⟩ | ⟨h, i⟩ | ⟨h, i⟩)
    · change Fin 1 at i
      fin_cases i
      simp [f]
    · change Fin 1 at j
      fin_cases j
      have h5' : abel_gen {w | NECRel σ w} (.x (0 : Fin 1)) +
          abel_gen {w | NECRel σ w} (.e (0 : Fin 1)) = 0 := by
        change ∑ i : Fin 1, abel_gen {w | NECRel σ w} (.x i) +
          ∑ i : Fin 1, abel_gen {w | NECRel σ w} (.e i) + 0 = 0 at h5
        simpa using h5
      simp [f, neg_eq_of_add_eq_zero_right h5']
    · change Fin 1 at j
      fin_cases j
      change Fin 2 at l
      fin_cases l
      · simp [f]
      · refine Eq.trans ?_ (h4 (0 : Fin 1))
        simp [f]
    · exact i.elim0
    · exact i.elim0
    · exact absurd h (by simp [σ])

/-! ## Section 9.3 -/

theorem abel_polygon (m : ℕ) [NeZero m] :
    Nonempty (Abelianization (RightAngledPolygonGroup m) ≃*
      Multiplicative (ZMod m → ZMod 2)) := by
  have : Fintype (ZMod m) := ZMod.fintype m
  refine abel_equiv _ (fun i => Pi.single i 1) ?_ ?_
    (abel_piHom (abel_gen _) fun i => ?_) ?_
  · rintro r (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · simp only [map_pow, FreeGroup.lift_apply_of, ← ofAdd_nsmul, abel_two_smul, ofAdd_zero]
    · simp only [map_pow, map_mul, FreeGroup.lift_apply_of, ← ofAdd_nsmul, ← ofAdd_add,
        abel_two_smul, ofAdd_zero]
  · exact abel_pi_top _ fun i => ⟨i, rfl⟩
  · have h := abel_gen_rel ({w | ∃ i : ZMod m, w = FreeGroup.of i ^ 2} ∪
      {w | ∃ i : ZMod m, w = (FreeGroup.of i * FreeGroup.of (i + 1)) ^ 2}) _ (.inl ⟨i, rfl⟩)
    simpa only [map_pow, FreeGroup.lift_apply_of, ← ofAdd_nsmul, ofAdd_eq_one] using h
  · intro i
    simp

/-- Reindexing of `(ℤ/2)^ι`. -/
theorem abel_reindex {G ι : Type} [Group G] [Fintype ι] (n : ℕ) (hn : Fintype.card ι = n)
    (h : Nonempty (G ≃* Multiplicative (ι → ZMod 2))) :
    Nonempty (G ≃* Multiplicative (Fin n → ZMod 2)) := by
  obtain ⟨e⟩ := h
  exact ⟨e.trans (AddEquiv.toMultiplicative
    (AddEquiv.arrowCongr (Fintype.equivFinOfCardEq hn) (AddEquiv.refl _)))⟩

theorem sec_9_3_abelianization_proof (m : ℕ) (hm : 0 < m) :
    Nonempty (Abelianization (RightAngledPolygonGroup m) ≃*
      Multiplicative (Fin m → ZMod 2)) := by
  have : NeZero m := ⟨hm.ne'⟩
  have : Fintype (ZMod m) := ZMod.fintype m
  exact abel_reindex m (ZMod.card m) (abel_polygon m)

theorem sec_9_3_case_1_proof (u : ℕ) (hu : 1 ≤ u) :
    Nonempty (Abelianization (NECGroup ⟨1, false, List.replicate u 2, []⟩) ≃*
      Multiplicative (ZMod 4 × (Fin (u - 1) → ZMod 2))) := by
  obtain ⟨n, rfl⟩ : ∃ n, u = n + 1 := ⟨u - 1, by omega⟩
  change Nonempty (_ ≃* Multiplicative (ZMod 4 × (Fin n → ZMod 2)))
  let σ : NECSignature := ⟨1, false, List.replicate (n + 1) 2, []⟩
  let ε : Fin σ.cone.length ≃ Fin (n + 1) := finCongr (by simp [σ])
  let F : Fin (n + 1) → ZMod 4 × (Fin n → ZMod 2) :=
    Fin.snoc (α := fun _ => ZMod 4 × (Fin n → ZMod 2)) (fun i => (0, Pi.single i 1))
      (-(2 • 1), -∑ i, Pi.single i 1)
  have hF : ∀ i : Fin n, F i.castSucc = (0, Pi.single i 1) := fun i => by simp [F]
  have hF' : F (Fin.last n) = (-(2 • 1), -∑ i, Pi.single i 1) := by simp [F]
  let f : NECGen σ → ZMod 4 × (Fin n → ZMod 2) := fun
    | .x i => F (ε i)
    | .d _ _ => (1, 0)
    | .e _ => 0
    | .c _ _ => 0
    | .a _ _ => 0
    | .b _ _ => 0
  have hcone : ∀ i, σ.cone.get i = 2 := fun i => by simp [σ]
  obtain ⟨h1, -, -, -, h5⟩ := (abel_nec_iff σ (abel_gen {w | NECRel σ w}) _
    (abel_surface_neg σ rfl _)).1 (abel_gen_rel _)
  let X : Fin (n + 1) → Additive (Abelianization (NECGroup σ)) := fun i =>
    abel_gen {w | NECRel σ w} (.x (ε.symm i))
  let D : Additive (Abelianization (NECGroup σ)) :=
    abel_gen {w | NECRel σ w} (.d rfl (0 : Fin 1))
  have hX : ∀ i, 2 • X i = 0 := fun i => by
    have := h1 (ε.symm i)
    rwa [hcone] at this
  have hlong : ∑ i : Fin n, X i.castSucc + X (Fin.last n) + 2 • D = 0 := by
    rw [← Fin.sum_univ_castSucc, Equiv.sum_comp ε.symm fun i => abel_gen {w | NECRel σ w} (.x i)]
    change _ + ∑ j : Fin 0, _ + ∑ i : Fin 1, _ = 0 at h5
    rw [Fin.sum_univ_zero, add_zero, Fin.sum_univ_one] at h5
    exact h5
  have hD : 4 • D = 0 := by
    have h := congrArg (fun z => 2 • z) hlong
    simp only [smul_add, ← Finset.sum_nsmul, hX, Finset.sum_const_zero, zero_add, smul_zero,
      ← mul_nsmul] at h
    exact h
  refine abel_equiv {w | NECRel σ w} f ?_ ?_
    (AddMonoidHom.coprod (abel_zmodHom 4 D hD)
      (abel_piHom (fun i : Fin n => X i.castSucc) fun i => hX _)) ?_
  · refine (abel_nec_iff σ f _ (abel_surface_neg σ rfl _)).2 ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [hcone]
      change 2 • F (ε i) = 0
      refine Fin.lastCases ?_ (fun k => ?_) (ε i)
      · rw [hF']
        exact Prod.ext rfl (abel_two_smul _)
      · rw [hF]
        exact Prod.ext rfl (abel_two_smul _)
    · exact fun j => j.elim0
    · exact fun j => j.elim0
    · exact fun j => j.elim0
    · change ∑ i, F (ε i) + ∑ j : Fin 0, _ + ∑ i : Fin 1, 2 • ((1, 0) : ZMod 4 × _) = 0
      rw [Equiv.sum_comp ε F, Fin.sum_univ_castSucc, Fin.sum_univ_zero, Fin.sum_univ_one, hF',
        add_zero]
      simp only [hF]
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum]
  · refine eq_top_iff.2 fun y _ => abel_prod_mem 4 (AddSubgroup.closure (Set.range f)) ?_ ?_ y
    · exact AddSubgroup.subset_closure ⟨.d rfl (0 : Fin 1), rfl⟩
    · intro b
      refine abel_pi_mem ((AddSubgroup.closure (Set.range f)).comap (AddMonoidHom.inr _ _))
        (fun i => AddSubgroup.subset_closure ⟨.x (ε.symm i.castSucc), ?_⟩) b
      change F (ε (ε.symm i.castSucc)) = _
      rw [Equiv.apply_symm_apply, hF]
      rfl
  · rintro (i | j | ⟨j, l⟩ | ⟨h, i⟩ | ⟨h, i⟩ | ⟨h, i⟩)
    · obtain ⟨k, rfl⟩ := ε.symm.surjective i
      change AddMonoidHom.coprod _ _ (F (ε (ε.symm k))) = X k
      rw [Equiv.apply_symm_apply]
      refine Fin.lastCases ?_ (fun k => ?_) k
      · rw [hF', AddMonoidHom.coprod_apply]
        simp only [map_neg, map_nsmul, map_sum, abel_zmodHom_one, abel_piHom_single]
        rw [← sub_eq_zero, ← neg_eq_zero, ← hlong]
        abel
      · rw [hF, AddMonoidHom.coprod_apply]
        simp
    · exact j.elim0
    · exact j.elim0
    · exact absurd h (by simp [σ])
    · exact absurd h (by simp [σ])
    · change Fin 1 at i
      fin_cases i
      change AddMonoidHom.coprod _ _ ((1, 0) : ZMod 4 × (Fin n → ZMod 2)) = D
      simp

theorem sec_9_3_case_2_proof (u s : ℕ) :
    Nonempty (Abelianization (NECGroup ⟨0, true, List.replicate u 2, [List.replicate s 2]⟩) ≃*
      Multiplicative (Fin (u + max s 1) → ZMod 2)) := by
  let σ : NECSignature := ⟨0, true, List.replicate u 2, [List.replicate s 2]⟩
  refine abel_reindex (ι := Fin σ.cone.length ⊕ Fin (max s 1)) _ (by simp [σ]) ?_
  have hM : 0 < max s 1 := by omega
  let E : Fin σ.cone.length ⊕ Fin (max s 1) → ZMod 2 := ∑ i, Pi.single (Sum.inl i) 1
  let f : NECGen σ → Fin σ.cone.length ⊕ Fin (max s 1) → ZMod 2 := fun
    | .x i => Pi.single (.inl i) 1
    | .e _ => -E
    | .c _ l => Pi.single (.inr ⟨l.val % max s 1, Nat.mod_lt _ hM⟩) 1
    | .a _ _ => 0
    | .b _ _ => 0
    | .d _ _ => 0
  have hcone : ∀ i, σ.cone.get i = 2 := fun i => by simp [σ]
  have hlen : ∀ j, (σ.cycles.get j).length = s := fun j => by
    change Fin 1 at j
    fin_cases j
    simp [σ]
  obtain ⟨h1, h2, -, h4, h5⟩ := (abel_nec_iff σ (abel_gen {w | NECRel σ w}) 0
    (abel_surface_pos σ rfl _)).1 (abel_gen_rel _)
  let j₀ : Fin σ.cycles.length := (0 : Fin 1)
  let v : Fin σ.cone.length ⊕ Fin (max s 1) → Additive (Abelianization (NECGroup σ)) :=
    Sum.elim (fun i => abel_gen {w | NECRel σ w} (.x i))
      fun k => abel_gen {w | NECRel σ w} (.c j₀ ⟨k.val, by rw [hlen]; omega⟩)
  have hv : ∀ i, 2 • v i = 0 := by
    rintro (i | k)
    · have := h1 i
      rwa [hcone] at this
    · exact h2 _ _
  refine abel_equiv {w | NECRel σ w} f ?_ (abel_pi_top f ?_) (abel_piHom v hv) ?_
  · refine (abel_nec_iff σ f 0 (abel_surface_pos σ rfl _)).2 ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [hcone]
      exact abel_two_smul _
    · exact fun j l => abel_two_smul _
    · intro j l
      have : (σ.cycles.get j).get l = 2 := by
        change Fin 1 at j
        fin_cases j
        simp [σ]
      rw [this]
      exact abel_two_smul _
    · intro j
      have : s % max s 1 = 0 := by
        rcases Nat.eq_zero_or_pos s with rfl | hs
        · rfl
        · rw [max_eq_left hs, Nat.mod_self]
      refine congrArg (fun k => Pi.single (Sum.inr k) 1) (Fin.ext ?_)
      change 0 % max s 1 = (σ.cycles.get j).length % max s 1
      rw [hlen, this, Nat.zero_mod]
    · change E + ∑ j : Fin 1, -E + 0 = 0
      rw [Fin.sum_univ_one, add_neg_cancel, add_zero]
  · rintro (i | k)
    · exact ⟨.x i, rfl⟩
    · refine ⟨.c j₀ ⟨k.val, by rw [hlen]; omega⟩, ?_⟩
      simp [f, Nat.mod_eq_of_lt k.isLt]
  · rintro (i | j | ⟨j, l⟩ | ⟨h, i⟩ | ⟨h, i⟩ | ⟨h, i⟩)
    · exact abel_piHom_single v hv _
    · change Fin 1 at j
      fin_cases j
      change abel_piHom v hv (-E) = abel_gen {w | NECRel σ w} (.e j₀)
      simp only [E, map_neg, map_sum, abel_piHom_single]
      refine neg_eq_of_add_eq_zero_right ?_
      change _ + ∑ j : Fin 1, _ + 0 = 0 at h5
      rw [add_zero, Fin.sum_univ_one] at h5
      exact h5
    · obtain rfl : j = j₀ := by
        change Fin 1 at j
        exact Subsingleton.elim (α := Fin 1) _ _
      refine (abel_piHom_single v hv _).trans ?_
      have hl := l.isLt
      have hs := hlen j₀
      rcases Nat.lt_or_ge l.val (max s 1) with hlt | hge
      · change abel_gen {w | NECRel σ w} (.c j₀ ⟨l.val % max s 1, _⟩) = _
        congr 2
        exact Fin.ext (Nat.mod_eq_of_lt hlt)
      · have hls : l.val = max s 1 := by omega
        have hl' : l = Fin.last _ := Fin.ext (by rw [Fin.val_last]; omega)
        refine Eq.trans ?_ ((h4 j₀).trans (by rw [hl']))
        change abel_gen {w | NECRel σ w} (.c j₀ ⟨l.val % max s 1, _⟩) = _
        congr 2
        exact Fin.ext (by simp [hls])
    · exact i.elim0
    · exact i.elim0
    · exact absurd h (by simp [σ])

end NECRigidity
