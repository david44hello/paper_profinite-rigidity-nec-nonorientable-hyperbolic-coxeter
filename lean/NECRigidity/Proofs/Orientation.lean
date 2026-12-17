-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import NECRigidity.Defs.Surface

/-!
# Orientation and the Heisenberg group over `ℤ/3`

* `Heis3`: the Heisenberg group over `ℤ/3`, with the coordinate homomorphisms `heisX`, `heisY`.
* `orient_heis_lift_iff`: two homomorphisms `u, v : π_1(Σ_g) → ℤ/3` are the coordinates of a
  homomorphism to `Heis3` if and only if their intersection number is `0`.
* `orient_form_ne_zero`: for `g ≥ 1` the intersection form is not zero.
* `orient_transfer`: if two surjections `a, b : π_1(Σ_g) → B` factor all homomorphisms to `Heis3`,
  and `α`, `β` induce the same automorphism of `B`, then `α` reverses the orientation if and only if
  `β` does.
-/

@[expose] public section

namespace NECRigidity

/-! ## The Heisenberg group -/

/-- The Heisenberg group over `ℤ/3`, with
`(x, y, z) (x', y', z') = (x + x', y + y', z + z' + x y')`. -/
@[ext]
structure Heis3 : Type where
  /-- The first coordinate. -/
  x : ZMod 3
  /-- The second coordinate. -/
  y : ZMod 3
  /-- The central coordinate. -/
  z : ZMod 3

instance : Mul Heis3 := ⟨fun p q => ⟨p.x + q.x, p.y + q.y, p.z + q.z + p.x * q.y⟩⟩

instance : One Heis3 := ⟨⟨0, 0, 0⟩⟩

instance : Inv Heis3 := ⟨fun p => ⟨-p.x, -p.y, -p.z + p.x * p.y⟩⟩

@[simp] theorem orient_mul_x (p q : Heis3) : (p * q).x = p.x + q.x := rfl
@[simp] theorem orient_mul_y (p q : Heis3) : (p * q).y = p.y + q.y := rfl
@[simp] theorem orient_mul_z (p q : Heis3) : (p * q).z = p.z + q.z + p.x * q.y := rfl
@[simp] theorem orient_one_x : (1 : Heis3).x = 0 := rfl
@[simp] theorem orient_one_y : (1 : Heis3).y = 0 := rfl
@[simp] theorem orient_one_z : (1 : Heis3).z = 0 := rfl
@[simp] theorem orient_inv_x (p : Heis3) : p⁻¹.x = -p.x := rfl
@[simp] theorem orient_inv_y (p : Heis3) : p⁻¹.y = -p.y := rfl
@[simp] theorem orient_inv_z (p : Heis3) : p⁻¹.z = -p.z + p.x * p.y := rfl

instance : Group Heis3 where
  mul_assoc p q r := by
    ext
    · simp [add_assoc]
    · simp [add_assoc]
    · simp only [orient_mul_x, orient_mul_y, orient_mul_z]; ring
  one_mul p := by ext <;> simp
  mul_one p := by ext <;> simp
  inv_mul_cancel p := by ext <;> simp

instance : Finite Heis3 :=
  Finite.of_injective (fun p : Heis3 => (p.x, p.y, p.z)) fun p q h => by
    simp only [Prod.mk.injEq] at h
    exact Heis3.ext h.1 h.2.1 h.2.2

/-- The first coordinate, as a homomorphism. -/
def heisX : Heis3 →* Multiplicative (ZMod 3) where
  toFun p := Multiplicative.ofAdd p.x
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The second coordinate, as a homomorphism. -/
def heisY : Heis3 →* Multiplicative (ZMod 3) where
  toFun p := Multiplicative.ofAdd p.y
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The homomorphism `x ↦ (x, 0, 0)`. -/
def orient_inX : Multiplicative (ZMod 3) →* Heis3 where
  toFun t := ⟨t.toAdd, 0, 0⟩
  map_one' := rfl
  map_mul' s t := by ext <;> simp

/-- The homomorphism `z ↦ (0, 0, z)`. -/
def orient_inZ : Multiplicative (ZMod 3) →* Heis3 where
  toFun t := ⟨0, 0, t.toAdd⟩
  map_one' := rfl
  map_mul' s t := by ext <;> simp

theorem orient_comm (p q : Heis3) :
    p * q * p⁻¹ * q⁻¹ = orient_inZ (Multiplicative.ofAdd (p.x * q.y - q.x * p.y)) := by
  ext
  · simp [orient_inZ]
  · simp [orient_inZ]
  · simp only [orient_inZ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, orient_mul_x, orient_mul_z,
      orient_inv_x, orient_inv_y, orient_inv_z]
    ring

/-! ## Homomorphisms from a surface group -/

/-- The long relator of the surface group. -/
abbrev orient_word (g : ℕ) : FreeGroup (SurfaceGen g) :=
  (List.ofFn fun i : Fin g =>
    FreeGroup.of (SurfaceGen.a i) * FreeGroup.of (SurfaceGen.b i) *
      (FreeGroup.of (SurfaceGen.a i))⁻¹ * (FreeGroup.of (SurfaceGen.b i))⁻¹).prod

theorem orient_lift_word {g : ℕ} {H : Type} [Group H] (f : SurfaceGen g → H) :
    FreeGroup.lift f (orient_word g) =
      (List.ofFn fun i : Fin g => f (.a i) * f (.b i) * (f (.a i))⁻¹ * (f (.b i))⁻¹).prod := by
  rw [orient_word, map_list_prod, List.map_ofFn]
  congr 2
  funext i
  simp

theorem orient_lift_heis {g : ℕ} (f : SurfaceGen g → Heis3) :
    FreeGroup.lift f (orient_word g) = orient_inZ (Multiplicative.ofAdd
      (∑ i : Fin g, ((f (.a i)).x * (f (.b i)).y - (f (.b i)).x * (f (.a i)).y))) := by
  rw [orient_lift_word, ofAdd_sum, ← List.prod_ofFn, map_list_prod, List.map_ofFn]
  congr 2
  funext i
  exact orient_comm _ _

theorem orient_inZ_eq_one {t : ZMod 3} : orient_inZ (Multiplicative.ofAdd t) = 1 ↔ t = 0 :=
  ⟨fun h => congrArg Heis3.z h, fun h => by rw [h]; rfl⟩

theorem orient_word_eq_one (g : ℕ) : PresentedGroup.mk _ (orient_word g) = (1 : SurfaceGroup g) :=
  PresentedGroup.one_of_mem rfl

/-- Two homomorphisms to `ℤ/3` lift to the Heisenberg group if and only if their intersection number
is zero. -/
theorem orient_heis_lift_iff {g : ℕ} (u v : SurfaceGroup g →* Multiplicative (ZMod 3)) :
    (∃ w : SurfaceGroup g →* Heis3, heisX.comp w = u ∧ heisY.comp w = v) ↔
      intersectionForm u v = 0 := by
  constructor
  · rintro ⟨w, rfl, rfl⟩
    have h1 : FreeGroup.lift (fun s => w (PresentedGroup.of s)) (orient_word g) = 1 := by
      have h2 : FreeGroup.lift (fun s => w (PresentedGroup.of s)) =
          w.comp (PresentedGroup.mk _) :=
        FreeGroup.ext_hom _ _ fun s => FreeGroup.lift_apply_of
      rw [h2, MonoidHom.comp_apply, orient_word_eq_one, map_one]
    rw [orient_lift_heis, orient_inZ_eq_one] at h1
    exact h1
  · intro h
    let f : SurfaceGen g → Heis3 := fun s =>
      ⟨(u (PresentedGroup.of s)).toAdd, (v (PresentedGroup.of s)).toAdd, 0⟩
    have hf : ∀ r ∈ ({orient_word g} : Set (FreeGroup (SurfaceGen g))),
        FreeGroup.lift f r = 1 := by
      rintro r rfl
      rw [orient_lift_heis, orient_inZ_eq_one]
      exact h
    refine ⟨PresentedGroup.toGroup hf, ?_, ?_⟩
    · ext s
      simp [PresentedGroup.toGroup.of, heisX, f]
    · ext s
      simp [PresentedGroup.toGroup.of, heisY, f]

/-- Every function on the generators extends to a homomorphism to `ℤ/3`. -/
theorem orient_exists_char {g : ℕ} (f : SurfaceGen g → ZMod 3) :
    ∃ u : SurfaceGroup g →* Multiplicative (ZMod 3),
      ∀ s, u (PresentedGroup.of s) = Multiplicative.ofAdd (f s) := by
  have hf : ∀ r ∈ ({orient_word g} : Set (FreeGroup (SurfaceGen g))),
      FreeGroup.lift (fun s => Multiplicative.ofAdd (f s)) r = 1 := by
    rintro r rfl
    rw [orient_lift_word]
    refine List.prod_eq_one fun t ht => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ht
    rw [mul_inv_cancel_comm, mul_inv_cancel]
  exact ⟨PresentedGroup.toGroup hf, fun s => PresentedGroup.toGroup.of hf⟩

/-- For `g ≥ 1` the intersection form is not zero. -/
theorem orient_form_ne_zero {g : ℕ} (hg : 1 ≤ g) :
    ∃ u v : SurfaceGroup g →* Multiplicative (ZMod 3), intersectionForm u v ≠ 0 := by
  obtain ⟨u, hu⟩ := orient_exists_char (g := g) fun s =>
    match s with
    | .a i => if i = ⟨0, hg⟩ then 1 else 0
    | .b _ => 0
  obtain ⟨v, hv⟩ := orient_exists_char (g := g) fun s =>
    match s with
    | .a _ => 0
    | .b _ => 1
  refine ⟨u, v, ?_⟩
  simp [intersectionForm, hu, hv]

/-! ## Characters factor -/

/-- If all homomorphisms to the Heisenberg group factor through `a`, then so do all homomorphisms to
`ℤ/3`. -/
theorem orient_char_factor {G B : Type} [Group G] [Group B] (a : G →* B)
    (hfa : ∀ w : G →* Heis3, ∃ w' : B →* Heis3, w = w'.comp a)
    (u : G →* Multiplicative (ZMod 3)) :
    ∃ u' : B →* Multiplicative (ZMod 3), u = u'.comp a := by
  obtain ⟨w', hw'⟩ := hfa (orient_inX.comp u)
  refine ⟨heisX.comp w', ?_⟩
  rw [MonoidHom.comp_assoc, ← hw']
  exact MonoidHom.ext fun _ => rfl

/-! ## Bilinear forms with the same zeros -/

theorem orient_map_pow {V : Type} [Monoid V] (f : V → ZMod 3) (hf : ∀ v w, f (v * w) = f v + f w)
    (v : V) (n : ℕ) : f (v ^ n) = n * f v := by
  induction n with
  | zero =>
    have h := hf 1 1
    rw [mul_one] at h
    simpa using h
  | succ n ih => rw [pow_succ, hf, ih]; push_cast; ring

/-- Two additive functions to `ℤ/3` with the same zeros are proportional. -/
theorem orient_prop_one {V : Type} [Monoid V] (f h : V → ZMod 3)
    (hf : ∀ v w, f (v * w) = f v + f w) (hh : ∀ v w, h (v * w) = h v + h w)
    (h0 : ∀ v, f v = 0 ↔ h v = 0) (v w : V) : f w * h v = f v * h w := by
  have h1 : f (v ^ (f w).val * w ^ (-f v).val) = 0 := by
    rw [hf, orient_map_pow f hf, orient_map_pow f hf, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  have h2 := (h0 _).1 h1
  rw [hh, orient_map_pow h hh, orient_map_pow h hh, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val] at h2
  linear_combination h2

/-- Two bilinear forms to `ℤ/3` with the same zeros are proportional. -/
theorem orient_prop_two {V : Type} [Monoid V] (I J : V → V → ZMod 3)
    (hI1 : ∀ u u' v, I (u * u') v = I u v + I u' v) (hI2 : ∀ u v v', I u (v * v') = I u v + I u v')
    (hJ1 : ∀ u u' v, J (u * u') v = J u v + J u' v) (hJ2 : ∀ u v v', J u (v * v') = J u v + J u v')
    (h0 : ∀ u v, I u v = 0 ↔ J u v = 0) :
    ∃ k : ZMod 3, k ≠ 0 ∧ ∀ u v, J u v = k * I u v := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  by_cases hz : ∀ u v, I u v = 0
  · exact ⟨1, one_ne_zero, fun u v => by rw [hz, (h0 u v).1 (hz u v), mul_zero]⟩
  push Not at hz
  obtain ⟨u₀, v₀, h₀⟩ := hz
  have hr : ∀ u v w, I u w * J u v = I u v * J u w := fun u =>
    orient_prop_one (I u) (J u) (hI2 u) (hJ2 u) (h0 u)
  have hl : ∀ v u w, I w v * J u v = I u v * J w v := fun v =>
    orient_prop_one (I · v) (J · v) (hI1 · · v) (hJ1 · · v) (h0 · v)
  have key : ∀ u v, I u₀ v₀ * J u v = J u₀ v₀ * I u v := by
    intro u v
    by_cases h1 : I u v₀ = 0
    · by_cases h2 : I u₀ v = 0
      · have h3 := hr (u₀ * u) v v₀
        rw [hI1, hI1, hJ1, hJ1, h1, h2, (h0 _ _).1 h1, (h0 _ _).1 h2] at h3
        linear_combination h3
      · refine mul_left_cancel₀ h2 ?_
        linear_combination I u₀ v₀ * hl v u u₀ + I u v * hr u₀ v v₀
    · refine mul_left_cancel₀ h1 ?_
      linear_combination I u₀ v₀ * hr u v v₀ + I u v * hl v₀ u u₀
  refine ⟨J u₀ v₀ * (I u₀ v₀)⁻¹, mul_ne_zero (fun h => h₀ ((h0 _ _).2 h)) (inv_ne_zero h₀), ?_⟩
  intro u v
  refine mul_left_cancel₀ h₀ ?_
  rw [key u v]
  linear_combination (-(J u₀ v₀ * I u v)) * mul_inv_cancel₀ h₀

/-! ## The transfer of the orientation -/

theorem orient_form_mul_left {g : ℕ} (u u' v : SurfaceGroup g →* Multiplicative (ZMod 3)) :
    intersectionForm (u * u') v = intersectionForm u v + intersectionForm u' v := by
  simp only [intersectionForm, ← Finset.sum_add_distrib, MonoidHom.mul_apply, toAdd_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem orient_form_mul_right {g : ℕ} (u v v' : SurfaceGroup g →* Multiplicative (ZMod 3)) :
    intersectionForm u (v * v') = intersectionForm u v + intersectionForm u v' := by
  simp only [intersectionForm, ← Finset.sum_add_distrib, MonoidHom.mul_apply, toAdd_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The zeros of the intersection form, in terms of homomorphisms from the quotient `B`. -/
theorem orient_form_comp_zero {g : ℕ} {B : Type} [Group B] (a : SurfaceGroup g →* B)
    (ha : Function.Surjective a)
    (hfa : ∀ w : SurfaceGroup g →* Heis3, ∃ w' : B →* Heis3, w = w'.comp a)
    (u v : B →* Multiplicative (ZMod 3)) :
    intersectionForm (u.comp a) (v.comp a) = 0 ↔
      ∃ w : B →* Heis3, heisX.comp w = u ∧ heisY.comp w = v := by
  rw [← orient_heis_lift_iff]
  constructor
  · rintro ⟨w, hu, hv⟩
    obtain ⟨w', rfl⟩ := hfa w
    exact ⟨w', (MonoidHom.cancel_right ha).1 hu, (MonoidHom.cancel_right ha).1 hv⟩
  · rintro ⟨w, rfl, rfl⟩
    exact ⟨w.comp a, rfl, rfl⟩

/-- The orientation condition, in terms of homomorphisms from the quotient `B`. -/
theorem orient_reverses_iff {g : ℕ} {B : Type} [Group B] (a : SurfaceGroup g →* B)
    (hfa : ∀ w : SurfaceGroup g →* Heis3, ∃ w' : B →* Heis3, w = w'.comp a)
    (α : MulAut (SurfaceGroup g)) (c : MulAut B) (hα : ∀ x, a (α x) = c (a x)) :
    ReversesOrientation α ↔ ∀ u v : B →* Multiplicative (ZMod 3),
      intersectionForm ((u.comp c.toMonoidHom).comp a) ((v.comp c.toMonoidHom).comp a) =
        -intersectionForm (u.comp a) (v.comp a) := by
  have hc : ∀ u : B →* Multiplicative (ZMod 3),
      (u.comp a).comp α.toMonoidHom = (u.comp c.toMonoidHom).comp a := fun u =>
    MonoidHom.ext fun x => congrArg u (hα x)
  constructor
  · intro h u v
    rw [← hc, ← hc]
    exact h _ _
  · intro h u v
    obtain ⟨u', rfl⟩ := orient_char_factor a hfa u
    obtain ⟨v', rfl⟩ := orient_char_factor a hfa v
    rw [hc, hc]
    exact h _ _

/-- If two surjections `a`, `b` from the surface group to `B` factor all homomorphisms to the
Heisenberg group, and the automorphisms `α`, `β` induce the same automorphism `c` of `B`, then `α`
reverses the orientation if and only if `β` does. -/
theorem orient_transfer {g : ℕ} {B : Type} [Group B] (a b : SurfaceGroup g →* B)
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (hfa : ∀ w : SurfaceGroup g →* Heis3, ∃ w' : B →* Heis3, w = w'.comp a)
    (hfb : ∀ w : SurfaceGroup g →* Heis3, ∃ w' : B →* Heis3, w = w'.comp b)
    (α β : MulAut (SurfaceGroup g)) (c : MulAut B)
    (hα : ∀ x, a (α x) = c (a x)) (hβ : ∀ x, b (β x) = c (b x)) :
    ReversesOrientation α ↔ ReversesOrientation β := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨k, hk, hab⟩ := orient_prop_two
    (fun u v : B →* Multiplicative (ZMod 3) => intersectionForm (u.comp a) (v.comp a))
    (fun u v : B →* Multiplicative (ZMod 3) => intersectionForm (u.comp b) (v.comp b))
    (fun u u' v => by simp only [MonoidHom.mul_comp, orient_form_mul_left])
    (fun u v v' => by simp only [MonoidHom.mul_comp, orient_form_mul_right])
    (fun u u' v => by simp only [MonoidHom.mul_comp, orient_form_mul_left])
    (fun u v v' => by simp only [MonoidHom.mul_comp, orient_form_mul_right])
    (fun u v =>
      (orient_form_comp_zero a ha hfa u v).trans (orient_form_comp_zero b hb hfb u v).symm)
  rw [orient_reverses_iff a hfa α c hα, orient_reverses_iff b hfb β c hβ]
  refine forall₂_congr fun u v => ?_
  rw [hab, hab, ← mul_neg]
  exact (mul_right_inj' hk).symm

end NECRigidity
