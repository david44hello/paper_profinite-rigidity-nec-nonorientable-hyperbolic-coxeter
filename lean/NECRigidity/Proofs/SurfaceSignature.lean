-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NECRigidity.Defs.Signature
import NECRigidity.Proofs.HomCount
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Detecting a reflection boundary by finite quotients

Each coordinate character of a non-orientable surface group lifts to the quaternion
group of order eight. Transfer all lifts simultaneously. Their projections distinguish
the same independent coordinates and vanish on every involution. For a signature
with mirrors but no interior cones, the reflections therefore contribute no parameters,
and the long relation eliminates one more generator.
-/

namespace NECRigidity
namespace SurfaceCharacters

open QuaternionGroup
private abbrev C₂ := Multiplicative (ZMod 2)
private abbrev Q₈ := QuaternionGroup 2
private abbrev ε : C₂ := Multiplicative.ofAdd (1 : ZMod 2)

private def parity : Q₈ →* C₂ where
  toFun
    | a _ => 1
    | xa _ => ε
  map_one' := rfl
  map_mul' := by
    rintro (i | i) (j | j) <;> try rfl
    change (1 : C₂) = ε * ε
    decide

private theorem parity_sq {x : Q₈} (hx : x ^ 2 = 1) : parity x = 1 := by
  cases x with
  | a i => rfl
  | xa i =>
    rw [sq, xa_mul_xa, add_sub_cancel_right, one_def, a.injEq] at hx
    exact False.elim ((by decide : (↑(2 : ℕ) : ZMod (2 * 2)) ≠ 0) hx)

private def cyclic : Multiplicative (ZMod (2 * 2)) →* Q₈ where
  toFun i := a i.toAdd
  map_one' := rfl
  map_mul' := by intros; rfl

private def assignment {k : ℕ} (i j t : Fin k) : Q₈ :=
  if i = t then xa 0 else if j = t then a 1 else 1

private theorem paired_squares {k : ℕ} {i j : Fin k} (hne : j ≠ i) :
    (List.ofFn fun t => assignment i j t ^ 2).prod = 1 := by
  let u : Multiplicative (ZMod (2 * 2)) := Multiplicative.ofAdd (2 : ZMod (2 * 2))
  let l (t : Fin k) := (if i = t then u else 1) * (if j = t then u else 1)
  have h (t : Fin k) : assignment i j t ^ 2 = cyclic (l t) := by
    by_cases hi : i = t
    · subst t
      simp only [assignment, l, ite_true, ite_eq_right hne, mul_one]
      rfl
    by_cases hj : j = t
    · simp only [assignment, l, ite_eq_right hi, ite_eq_left hj, one_mul]
      rfl
    simp [assignment, l, hi, hj]
  have he : (List.ofFn fun t => assignment i j t ^ 2) = (List.ofFn l).map cyclic := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext h)
  rw [he, ← map_list_prod, List.prod_ofFn]
  have hl : ∏ t, l t = 1 := by
    simp only [l, Finset.prod_mul_distrib, Fintype.prod_ite_eq]
    unfold u
    decide
  rw [hl, map_one]

/-- Two distinct generators can be sent to elements with the same square
but opposite parities. All remaining generators map to the identity. -/
private theorem lift_coordinate {k : ℕ} (hk : 2 ≤ k) (i : Fin k) :
    ∃ f : NonorientableSurfaceGroup k →* Q₈, ∀ t : Fin k,
      parity (f (PresentedGroup.of t)) = if i = t then ε else 1 := by
  have : Nontrivial (Fin k) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  obtain ⟨j, hj⟩ := exists_ne i
  let r := (List.ofFn fun t : Fin k => FreeGroup.of t ^ 2).prod
  have hr : ∀ w ∈ ({r} : Set (FreeGroup (Fin k))), FreeGroup.lift (assignment i j) w = 1 := by
    rintro w (rfl : w = r)
    simp only [r, map_list_prod, List.map_ofFn, Function.comp_def, map_pow, FreeGroup.lift_apply_of]
    exact paired_squares hj
  refine ⟨PresentedGroup.toGroup hr, fun t => ?_⟩
  rw [PresentedGroup.toGroup.of]
  by_cases hi : i = t
  · rw [assignment, ite_eq_left hi, ite_eq_left hi]; rfl
  rw [assignment, ite_eq_right hi, ite_eq_right hi]
  split <;> rfl

private def combine {G : Type} [Group G] {k : ℕ} (p : Fin k → G →* C₂)
    (z : Fin k → Bool) : G →* C₂ where
  toFun g := ∏ i, if z i then p i g else 1
  map_one' := by simp
  map_mul' := by
    intro x y
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by cases z i <;> simp

/-- On any group with the same finite quotients as the surface group there are at
least 2^k distinct binary characters that vanish on elements of order two. -/
private theorem many_characters {G : Type} [Group G] {k : ℕ} (hk : 2 ≤ k)
    (hq : SameFiniteQuotients G (NonorientableSurfaceGroup k)) :
    ∃ χ : (Fin k → Bool) → G →* C₂, Function.Injective χ ∧
      ∀ z x, x ^ 2 = 1 → χ z x = 1 := by
  choose f hf using lift_coordinate hk
  obtain ⟨g, hg⟩ := transfer_hom_family (G := NonorientableSurfaceGroup k) (H := G)
    (fun R _ _ => (hq R).symm) f
  let p (i : Fin k) := parity.comp (g i)
  refine ⟨combine p, ?_, ?_⟩
  · intro z w hz
    funext t
    obtain ⟨x, hx⟩ := hg (PresentedGroup.of t)
    have heval (v : Fin k → Bool) : combine p v x = if v t then ε else 1 := by
      change (∏ i, if v i then p i x else 1) = _
      rw [Finset.prod_eq_single t]
      · simp [p, hx, hf]
      · intro i _ hi
        simp [p, hx, hf, hi]
      · simp
    have h := (heval z).symm.trans ((DFunLike.congr_fun hz x).trans (heval w))
    cases hz' : z t <;> cases hw' : w t <;> simp [hz', hw', show ε ≠ 1 by decide,
      show (1 : C₂) ≠ ε by decide] at h ⊢
  · intro z x hx
    change (∏ i, if z i then p i x else 1) = 1
    have hp (i : Fin k) : p i x = 1 := parity_sq (by rw [← map_pow, hx, map_one])
    simp [hp]

private theorem square_c₂ (x : C₂) : x ^ 2 = 1 := by
  rw [sq]
  have h : ∀ y : ZMod 2, y + y = 0 := by decide
  exact h x.toAdd

private theorem surface_trivial (σ : NECSignature) (φ : FreeGroup (NECGen σ) →* C₂) :
    φ (surfaceWord σ) = 1 := by
  unfold surfaceWord
  split
  · rw [map_list_prod]
    apply List.prod_eq_one
    intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    simp only [map_mul, map_inv]
    rw [mul_right_comm, mul_inv_cancel_right, mul_inv_cancel]
  · rw [map_list_prod]
    apply List.prod_eq_one
    intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    rw [map_pow, square_c₂]

private abbrev mirror (g : ℕ) (b : Bool) (c : List ℕ) (cs : List (List ℕ)) : NECSignature :=
  ⟨g, b, [], c :: cs⟩

variable {g : ℕ} {b : Bool} {c : List ℕ} {cs : List (List ℕ)}

private def connector (φ : NECGroup (mirror g b c cs) →* C₂) (j : Fin (cs.length + 1)) :=
  φ (PresentedGroup.of (.e j))

/-- With no interior cones, the long relation determines the first connector. -/
private theorem connector_eq (φ : NECGroup (mirror g b c cs) →* C₂) :
    connector φ 0 = ((List.ofFn fun j : Fin cs.length => connector φ j.succ).prod)⁻¹ := by
  let σ := mirror g b c cs
  let ψ := φ.comp (PresentedGroup.mk {w | NECRel σ w})
  have h := congrArg (fun x => φ x) (PresentedGroup.one_of_mem
    (rels := {w | NECRel σ w}) NECRel.long)
  change ψ ((List.ofFn fun i => FreeGroup.of (NECGen.x (σ := σ) i)).prod *
     (List.ofFn fun j => FreeGroup.of (NECGen.e (σ := σ) j)).prod * surfaceWord σ) = φ 1 at h
  rw [map_mul, surface_trivial, mul_one, map_mul, map_one] at h
  have hnil : (List.ofFn fun i => FreeGroup.of (NECGen.x (σ := σ) i)) = [] :=
    List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn]; rfl)
  rw [hnil, List.prod_nil, map_one, one_mul, map_list_prod, List.map_ofFn] at h
  change (List.ofFn (connector φ)).prod = 1 at h
  rw [List.ofFn_succ, List.prod_cons] at h
  exact eq_inv_of_mul_eq_one_left h

private theorem mirror_ext (φ ψ : NECGroup (mirror g b c cs) →* C₂)
    (hφ : ∀ x, x ^ 2 = 1 → φ x = 1) (hψ : ∀ x, x ^ 2 = 1 → ψ x = 1)
    (he : ∀ j : Fin cs.length, connector φ j.succ = connector ψ j.succ)
    (ha : ∀ (h : b = true) i, φ (PresentedGroup.of (.a h i)) = ψ (PresentedGroup.of (.a h i)))
    (hb : ∀ (h : b = true) i, φ (PresentedGroup.of (.b h i)) = ψ (PresentedGroup.of (.b h i)))
    (hd : ∀ (h : b = false) i, φ (PresentedGroup.of (.d h i)) = ψ (PresentedGroup.of (.d h i))) :
    φ = ψ := by
  apply PresentedGroup.ext
  intro v
  cases v with
  | x i => exact Fin.elim0 i
  | e j =>
    change connector φ j = connector ψ j
    refine Fin.cases ?_ he j
    rw [connector_eq φ, connector_eq ψ, funext he]
  | c j l =>
    have hs : (PresentedGroup.of (.c j l) : NECGroup (mirror g b c cs)) ^ 2 = 1 := by
      have h := PresentedGroup.one_of_mem (rels := {w | NECRel (mirror g b c cs) w})
        (NECRel.reflection j l)
      rw [map_pow] at h
      exact h
    exact (hφ _ hs).trans (hψ _ hs).symm
  | a h i => exact ha h i
  | b h i => exact hb h i
  | d h i => exact hd h i

/-- One fewer binary parameter is available when there is a boundary. The other
boundary circles and their lists of corners are arbitrary. -/
private theorem mirror_bound {k : ℕ} (χ : (Fin k → Bool) → NECGroup (mirror g b c cs) →* C₂)
    (hinj : Function.Injective χ) (hkill : ∀ z x, x ^ 2 = 1 → χ z x = 1) :
    k ≤ (mirror g b c cs).alpha * g + cs.length := by
  let e (z : Fin k → Bool) (j : Fin cs.length) : ZMod 2 := (connector (χ z) j.succ).toAdd
  cases b with
  | false =>
    let d (z : Fin k → Bool) (i : Fin g) : ZMod 2 :=
      (χ z (PresentedGroup.of (.d rfl i))).toAdd
    have hin : Function.Injective (fun z => (d z, e z)) := by
      intro z w hw
      apply hinj
      have hd : d z = d w := congrArg Prod.fst hw
      have he : e z = e w := congrArg Prod.snd hw
      exact mirror_ext _ _ (hkill z) (hkill w) (fun j => congrFun he j)
        (by intro h; cases h) (by intro h; cases h) (fun _ i => congrFun hd i)
    have h := Fintype.card_le_of_injective _ hin
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, ZMod.card,
      Fintype.card_fin, ← pow_add] at h
    change k ≤ 1 * g + cs.length
    rw [one_mul]
    exact le_of_not_gt fun hlt => (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt).not_ge h
  | true =>
    let aVal (z : Fin k → Bool) (i : Fin g) : ZMod 2 :=
      (χ z (PresentedGroup.of (.a rfl i))).toAdd
    let bVal (z : Fin k → Bool) (i : Fin g) : ZMod 2 :=
      (χ z (PresentedGroup.of (.b rfl i))).toAdd
    have hin : Function.Injective (fun z => ((aVal z, bVal z), e z)) := by
      intro z w hw
      apply hinj
      have ha : aVal z = aVal w := congrArg (fun v => v.1.1) hw
      have hb : bVal z = bVal w := congrArg (fun v => v.1.2) hw
      have he : e z = e w := congrArg Prod.snd hw
      exact mirror_ext _ _ (hkill z) (hkill w) (fun j => congrFun he j)
        (fun _ i => congrFun ha i) (fun _ i => congrFun hb i) (by intro h; cases h)
    have h := Fintype.card_le_of_injective _ hin
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, ZMod.card,
      Fintype.card_fin, ← pow_add] at h
    change k ≤ 2 * g + cs.length
    rw [two_mul]
    exact le_of_not_gt fun hlt => (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt).not_ge h

private theorem no_mirror {k : ℕ} (hk : 2 ≤ k)
    (hq : SameFiniteQuotients (NECGroup (mirror g b c cs)) (NonorientableSurfaceGroup k)) :
    k ≤ (mirror g b c cs).alpha * g + cs.length := by
  obtain ⟨χ, hinj, hkill⟩ := many_characters hk hq
  exact mirror_bound χ hinj hkill

end SurfaceCharacters

/-- The double-cover signature and finite quotients recognize the closed
non-orientable surface signature. -/
public theorem sec_9_1_signature_proof (k : ℕ) (hk : 3 ≤ k) (σ : NECSignature) (hσ : σ.IsProper)
    (hf : σ.fuchsian = (k - 1, 0))
    (hq : SameFiniteQuotients (NECGroup σ) (NonorientableSurfaceGroup k)) :
    σ = ⟨k, false, [], []⟩ := by
  rcases σ with ⟨g, b, cone, cycles⟩
  have horder := congrArg (fun s : ℕ × Multiset ℕ => Multiset.card s.2) hf
  simp only [NECSignature.fuchsian, Multiset.card_add, Multiset.coe_card, Multiset.card_zero]
    at horder
  have hcone : cone = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst cone
  have hg := congrArg Prod.fst hf
  simp only [NECSignature.fuchsian] at hg
  cases cycles with
  | nil =>
    have hb : b = false := Bool.eq_false_of_not_eq_true (fun hb => hσ.2.2.1 hb rfl)
    subst b
    simp [NECSignature.alpha] at hg
    have h : g = k := by omega
    subst g
    rfl
  | cons c cs =>
    have h := SurfaceCharacters.no_mirror (g := g) (b := b) (c := c) (cs := cs) (by omega : 2 ≤ k) hq
    simp only [List.length_cons] at hg
    exfalso
    change k ≤ (NECSignature.mk g b [] (c :: cs)).alpha * g + cs.length at h
    omega

end NECRigidity
