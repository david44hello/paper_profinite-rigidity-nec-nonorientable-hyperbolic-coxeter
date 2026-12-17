-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.Data.ZMod.Basic
public import NECRigidity.Defs.Signature

/-!
# Surface groups and orientation

* `SurfaceGroup g`: the group `⟨a_1, b_1, …, a_g, b_g | ∏ a_i b_i a_i⁻¹ b_i⁻¹⟩ = π_1(Σ_g)`.
* `intersectionForm u v`: the intersection number modulo `3` of two homomorphisms
  `u, v : π_1(Σ_g) → ℤ/3`, that is, the cup product on `H¹(Σ_g; ℤ/3)`.
* `ReversesOrientation α`: the automorphism `α` multiplies the intersection form by `-1`.
* `NECSignature.sign σ`: the orientation character `NECGroup σ → {1, -1}`.
-/

@[expose] public section

namespace NECRigidity

/-- The generators `a_i`, `b_i` of a surface group. -/
inductive SurfaceGen (g : ℕ) : Type
  | a (i : Fin g)
  | b (i : Fin g)

/-- The fundamental group of the closed orientable surface of genus `g`. -/
abbrev SurfaceGroup (g : ℕ) : Type :=
  PresentedGroup {(List.ofFn fun i : Fin g =>
    FreeGroup.of (SurfaceGen.a i) * FreeGroup.of (SurfaceGen.b i) *
      (FreeGroup.of (SurfaceGen.a i))⁻¹ * (FreeGroup.of (SurfaceGen.b i))⁻¹).prod}

/-- The intersection number modulo `3` of two homomorphisms `π_1(Σ_g) → ℤ/3`:
`∑_i (u(a_i) v(b_i) - u(b_i) v(a_i))`. -/
def intersectionForm {g : ℕ} (u v : SurfaceGroup g →* Multiplicative (ZMod 3)) : ZMod 3 :=
  ∑ i : Fin g,
    ((u (PresentedGroup.of (SurfaceGen.a i))).toAdd * (v (PresentedGroup.of (SurfaceGen.b i))).toAdd -
      (u (PresentedGroup.of (SurfaceGen.b i))).toAdd * (v (PresentedGroup.of (SurfaceGen.a i))).toAdd)

/-- The automorphism `α` of `π_1(Σ_g)` reverses the orientation: it acts by `-1` on the cup product
`H¹(Σ_g; ℤ/3) × H¹(Σ_g; ℤ/3) → H²(Σ_g; ℤ/3)`. -/
def ReversesOrientation {g : ℕ} (α : MulAut (SurfaceGroup g)) : Prop :=
  ∀ u v : SurfaceGroup g →* Multiplicative (ZMod 3),
    intersectionForm (u.comp α.toMonoidHom) (v.comp α.toMonoidHom) = -intersectionForm u v

/-- The values of the orientation character on the generators: `-1` on the reflections `c_{j,l}` and
on the crosscap generators `d_i`, and `1` on the other generators. -/
def NECSignature.signGen (σ : NECSignature) : NECGen σ → ℤˣ
  | .c _ _ => -1
  | .d _ _ => -1
  | _ => 1

theorem NECSignature.signGen_rel (σ : NECSignature) (w : FreeGroup (NECGen σ)) (hw : NECRel σ w) :
    FreeGroup.lift σ.signGen w = 1 := by
  cases hw with
  | cone i => simp [signGen]
  | reflection j l => simp [signGen]
  | corner j l => simp [signGen]
  | connect j => simp [signGen]
  | long =>
    have h1 : (List.ofFn fun i : Fin σ.cone.length =>
        FreeGroup.lift σ.signGen (FreeGroup.of (NECGen.x i))).prod = 1 :=
      List.prod_eq_one (by simp [signGen])
    have h2 : (List.ofFn fun j : Fin σ.cycles.length =>
        FreeGroup.lift σ.signGen (FreeGroup.of (NECGen.e j))).prod = 1 :=
      List.prod_eq_one (by simp [signGen])
    have h3 : FreeGroup.lift σ.signGen (surfaceWord σ) = 1 := by
      unfold surfaceWord
      split
      · rw [map_list_prod, List.map_ofFn]
        exact List.prod_eq_one (by simp [List.mem_ofFn, signGen])
      · rw [map_list_prod, List.map_ofFn]
        exact List.prod_eq_one (by simp [List.mem_ofFn, signGen])
    rw [map_mul, map_mul, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn, h3, mul_one]
    exact (congrArg₂ (· * ·) h1 h2).trans (mul_one 1)

/-- The orientation character of the NEC group of signature `σ`. Its kernel is the
orientation-preserving subgroup. -/
def NECSignature.sign (σ : NECSignature) : NECGroup σ →* ℤˣ :=
  PresentedGroup.toGroup (f := σ.signGen) σ.signGen_rel

end NECRigidity
