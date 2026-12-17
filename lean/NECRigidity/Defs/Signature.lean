-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.ZMod.Defs
public import NECRigidity.Defs.Basic

/-!
# NEC signatures and the groups that they present

* `NECSignature`: the signature `(g; ±; [a_1, …, a_u]; {(b_{1,1}, …), …, (b_{k,1}, …)})` of (8.1).
* `NECSignature.IsProper`: the conditions stated with (8.1).
* `NECSignature.chi`: the orbifold Euler characteristic (8.2).
* `NECSignature.fuchsian`: the pair `(g_+; [m_1, …, m_r])` of Lemma 8.4.
* `NECGroup σ`: the group given by Macbeath's presentation for the signature `σ`.
* `NonorientableSurfaceGroup k`, `KleinBottleGroup`, `TriangleReflectionGroup p q r`,
  `RightAngledPolygonGroup m`: the groups of Theorem B, by the presentations printed there.

That the groups `NECGroup σ`, for `σ` proper with `χ < 0`, are up to isomorphism the proper
cocompact hyperbolic NEC groups is the theorem of Macbeath. It is not formalized here.
-/

@[expose] public section

namespace NECRigidity

/-- An NEC signature (8.1). `orientable = true` is the sign `+`. -/
structure NECSignature where
  /-- The genus `g` of the underlying surface. -/
  genus : ℕ
  /-- The sign: `true` for `+`, `false` for `-`. -/
  orientable : Bool
  /-- The orders `a_1, …, a_u` of the interior cone points. -/
  cone : List ℕ
  /-- The period cycles, one list of corner orders for each mirror boundary circle. -/
  cycles : List (List ℕ)

namespace NECSignature

/-- The number `α`: `2` for the sign `+`, and `1` for the sign `-`. -/
def alpha (σ : NECSignature) : ℕ := if σ.orientable then 2 else 1

/-- The conditions stated with (8.1): all orders are at least `2`; there is a mirror boundary circle
if the sign is `+`; and `g ≥ 1` if the sign is `-`. -/
def IsProper (σ : NECSignature) : Prop :=
  (∀ a ∈ σ.cone, 2 ≤ a) ∧ (∀ s ∈ σ.cycles, ∀ b ∈ s, 2 ≤ b) ∧
    (σ.orientable = true → σ.cycles ≠ []) ∧ (σ.orientable = false → 1 ≤ σ.genus)

/-- The orbifold Euler characteristic (8.2). -/
def chi (σ : NECSignature) : ℚ :=
  2 - (σ.alpha : ℚ) * σ.genus - σ.cycles.length
    - (σ.cone.map fun a : ℕ => 1 - 1 / (a : ℚ)).sum
    - 1 / 2 * (σ.cycles.flatten.map fun b : ℕ => 1 - 1 / (b : ℚ)).sum

/-- The signature `(g_+; [m_1, …, m_r])` of Lemma 8.4: `g_+ = α g + k - 1`, and two copies of each
interior cone order together with one copy of each corner order. -/
def fuchsian (σ : NECSignature) : ℕ × Multiset ℕ :=
  (σ.alpha * σ.genus + σ.cycles.length - 1,
    (σ.cone : Multiset ℕ) + (σ.cone : Multiset ℕ) + (σ.cycles.flatten : Multiset ℕ))

end NECSignature

/-- The orbifold Euler characteristic `2 - 2 g_+ - ∑ (1 - 1/m_i)` of a cocompact Fuchsian group of
signature `(g_+; [m_1, …, m_r])`. -/
def fuchsianChi (s : ℕ × Multiset ℕ) : ℚ :=
  2 - 2 * (s.1 : ℚ) - (s.2.map fun m : ℕ => 1 - 1 / (m : ℚ)).sum

/-- The generators of Macbeath's presentation. -/
inductive NECGen (σ : NECSignature) : Type
  /-- The elliptic generator `x_i` of an interior cone point. -/
  | x (i : Fin σ.cone.length)
  /-- The connecting generator `e_j` of a mirror boundary circle. -/
  | e (j : Fin σ.cycles.length)
  /-- The reflections `c_{j,0}, …, c_{j,s_j}` of a mirror boundary circle. -/
  | c (j : Fin σ.cycles.length) (l : Fin ((σ.cycles.get j).length + 1))
  /-- The handle generator `a_i`, for the sign `+`. -/
  | a (h : σ.orientable = true) (i : Fin σ.genus)
  /-- The handle generator `b_i`, for the sign `+`. -/
  | b (h : σ.orientable = true) (i : Fin σ.genus)
  /-- The crosscap generator `d_i`, for the sign `-`. -/
  | d (h : σ.orientable = false) (i : Fin σ.genus)

/-- The factor `∏ a_i b_i a_i⁻¹ b_i⁻¹` (sign `+`) or `∏ d_i²` (sign `-`) of the long relator. -/
def surfaceWord (σ : NECSignature) : FreeGroup (NECGen σ) :=
  if h : σ.orientable = true then
    (List.ofFn fun i => FreeGroup.of (NECGen.a h i) * FreeGroup.of (NECGen.b h i) *
      (FreeGroup.of (NECGen.a h i))⁻¹ * (FreeGroup.of (NECGen.b h i))⁻¹).prod
  else
    (List.ofFn fun i => FreeGroup.of (NECGen.d (Bool.eq_false_of_not_eq_true h) i) ^ 2).prod

/-- The relators of Macbeath's presentation. -/
inductive NECRel (σ : NECSignature) : FreeGroup (NECGen σ) → Prop
  /-- `x_i ^ a_i = 1`. -/
  | cone (i : Fin σ.cone.length) : NECRel σ (FreeGroup.of (NECGen.x i) ^ σ.cone.get i)
  /-- `c_{j,l}² = 1`. -/
  | reflection (j : Fin σ.cycles.length) (l : Fin ((σ.cycles.get j).length + 1)) :
      NECRel σ (FreeGroup.of (NECGen.c j l) ^ 2)
  /-- `(c_{j,l-1} c_{j,l}) ^ b_{j,l} = 1`. -/
  | corner (j : Fin σ.cycles.length) (l : Fin (σ.cycles.get j).length) :
      NECRel σ ((FreeGroup.of (NECGen.c j l.castSucc) * FreeGroup.of (NECGen.c j l.succ)) ^
        (σ.cycles.get j).get l)
  /-- `e_j⁻¹ c_{j,0} e_j = c_{j,s_j}`. -/
  | connect (j : Fin σ.cycles.length) :
      NECRel σ ((FreeGroup.of (NECGen.e j))⁻¹ * FreeGroup.of (NECGen.c j 0) *
        FreeGroup.of (NECGen.e j) * (FreeGroup.of (NECGen.c j (Fin.last _)))⁻¹)
  /-- `x_1 ⋯ x_u e_1 ⋯ e_k ∏ [a_i, b_i] = 1`, or `x_1 ⋯ x_u e_1 ⋯ e_k ∏ d_i² = 1`. -/
  | long : NECRel σ ((List.ofFn fun i => FreeGroup.of (NECGen.x i)).prod *
      (List.ofFn fun j => FreeGroup.of (NECGen.e j)).prod * surfaceWord σ)

/-- The group with Macbeath's presentation for the signature `σ`. -/
abbrev NECGroup (σ : NECSignature) : Type := PresentedGroup {w | NECRel σ w}

/-- `π_1(N_k) = ⟨d_1, …, d_k | d_1² ⋯ d_k² = 1⟩`, the group of the closed non-orientable surface
`N_k`. -/
abbrev NonorientableSurfaceGroup (k : ℕ) : Type :=
  PresentedGroup {(List.ofFn fun i : Fin k => FreeGroup.of i ^ 2).prod}

/-- The Klein bottle group `⟨a, b | a b a⁻¹ = b⁻¹⟩` of Section 9.1, with `a = 0` and `b = 1`. -/
abbrev KleinBottleGroup : Type :=
  PresentedGroup {FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1}

/-- `Δ*(p, q, r) = ⟨a, b, c | a² = b² = c² = (ab)^p = (bc)^q = (ca)^r = 1⟩`, with `a = 0`, `b = 1`,
`c = 2`. -/
abbrev TriangleReflectionGroup (p q r : ℕ) : Type :=
  PresentedGroup ({FreeGroup.of (0 : Fin 3) ^ 2, FreeGroup.of 1 ^ 2, FreeGroup.of 2 ^ 2,
    (FreeGroup.of 0 * FreeGroup.of 1) ^ p, (FreeGroup.of 1 * FreeGroup.of 2) ^ q,
    (FreeGroup.of 2 * FreeGroup.of 0) ^ r} : Set (FreeGroup (Fin 3)))

/-- `⟨c_1, …, c_m | c_i² = 1, (c_i c_{i+1})² = 1 (i mod m)⟩`, with the indices in `ℤ/m`. -/
abbrev RightAngledPolygonGroup (m : ℕ) : Type :=
  PresentedGroup ({w | ∃ i : ZMod m, w = FreeGroup.of i ^ 2} ∪
    {w | ∃ i : ZMod m, w = (FreeGroup.of i * FreeGroup.of (i + 1)) ^ 2})

end NECRigidity
