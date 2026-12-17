-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Involutions in `GL_2(ℤ)` with a nonzero fixed vector

An involution in `GL_2(ℤ)` that is not the identity and fixes a nonzero vector is conjugate to
`diag(1, -1)` or to the exchange of the two coordinates.

A basis that starts with a primitive fixed vector conjugates the involution to `!![1, n; 0, -1]`. A
shear changes `n` by an even integer, so `n = 0` or `n = 1`.
-/

@[expose] public section

namespace NECRigidity

/-- Matrices with equal entries are equal. -/
theorem invol_congr {a b c d a' b' c' d' : ℤ} (ha : a = a') (hb : b = b') (hc : c = c')
    (hd : d = d') : !![a, b; c, d] = !![a', b'; c', d'] := by
  rw [ha, hb, hc, hd]

/-- The invertible matrix with rows `(a, b)` and `(c, d)`, where `a d - b c = 1`. -/
def invol_unit (a b c d : ℤ) (h : a * d - b * c = 1) : Matrix.GeneralLinearGroup (Fin 2) ℤ where
  val := !![a, b; c, d]
  inv := !![d, -b; -c, a]
  val_inv := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    exact invol_congr (by linear_combination h) (by ring) (by ring) (by linear_combination h)
  inv_val := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    exact invol_congr (by linear_combination h) (by ring) (by ring) (by linear_combination h)

/-- A nonzero integer vector in the plane is a nonzero multiple of a primitive vector. -/
theorem invol_exists_primitive {v : Fin 2 → ℤ} (hv : v ≠ 0) :
    ∃ g p q s t : ℤ, g ≠ 0 ∧ v 0 = g * p ∧ v 1 = g * q ∧ s * p + t * q = 1 := by
  have hgcd : 0 < Int.gcd (v 0) (v 1) := by
    refine Nat.pos_of_ne_zero fun hzero => hv ?_
    obtain ⟨h0, h1⟩ := Int.gcd_eq_zero_iff.1 hzero
    ext i
    fin_cases i
    · exact h0
    · exact h1
  obtain ⟨p, q, hpq, hp, hq⟩ := Int.exists_gcd_one hgcd
  obtain ⟨s, t, hst⟩ := Int.isCoprime_iff_gcd_eq_one.2 hpq
  exact ⟨Int.gcd (v 0) (v 1), p, q, s, t, by exact_mod_cast hgcd.ne', by rw [mul_comm]; exact hp,
    by rw [mul_comm]; exact hq, hst⟩

/-- A basis that starts with a primitive fixed vector gives the form `!![1, n; 0, -1]`. -/
theorem invol_triangular (M : Matrix (Fin 2) (Fin 2) ℤ) (h2 : M * M = 1) (h1 : M ≠ 1)
    (v : Fin 2 → ℤ) (hv : v ≠ 0) (hfix : M.mulVec v = v) :
    ∃ (P : Matrix.GeneralLinearGroup (Fin 2) ℤ) (n : ℤ),
      P.val * M * P⁻¹.val = !![1, n; 0, -1] := by
  obtain ⟨g, p, q, s, t, hg, hp, hq, hst⟩ := invol_exists_primitive hv
  let P := invol_unit s t (-q) p (by linear_combination hst)
  have hPinv : P⁻¹.val = !![p, -t; -(-q), s] := rfl
  have hPval : P.val = !![s, t; -q, p] := rfl
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, M = !![a, b; c, d] := ⟨_, _, _, _, Matrix.eta_fin_two M⟩
  have hfix0 : a * p + b * q = p := by
    have hrow := congrFun hfix 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, hp, hq] at hrow
    exact mul_left_cancel₀ hg (by linear_combination hrow)
  have hfix1 : c * p + d * q = q := by
    have hrow := congrFun hfix 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, hp, hq] at hrow
    exact mul_left_cancel₀ hg (by linear_combination hrow)
  obtain ⟨n, m, hT⟩ : ∃ n m, P.val * !![a, b; c, d] * P⁻¹.val = !![1, n; 0, m] := by
    rw [hPval, hPinv, Matrix.mul_fin_two, Matrix.mul_fin_two]
    exact ⟨_, _, invol_congr (by linear_combination s * hfix0 + t * hfix1 + hst) rfl
      (by linear_combination p * hfix1 - q * hfix0) rfl⟩
  have hsq : !![1, n; 0, m] * !![1, n; 0, m] = (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    rw [← hT]
    calc P.val * !![a, b; c, d] * P⁻¹.val * (P.val * !![a, b; c, d] * P⁻¹.val)
        = P.val * !![a, b; c, d] * (P⁻¹.val * P.val) * !![a, b; c, d] * P⁻¹.val := by
          simp only [mul_assoc]
      _ = 1 := by
          rw [P.inv_mul, mul_one, mul_assoc P.val, h2, mul_one, P.mul_inv]
  rw [Matrix.mul_fin_two, Matrix.one_fin_two] at hsq
  have hn : 1 * n + n * m = 0 := congrFun (congrFun hsq 0) 1
  have hm : 0 * n + m * m = 1 := congrFun (congrFun hsq 1) 1
  refine ⟨P, n, ?_⟩
  rcases mul_self_eq_one_iff.1 (show m * m = 1 by linear_combination hm) with rfl | rfl
  · exfalso
    obtain rfl : n = 0 := by omega
    rw [← Matrix.one_fin_two] at hT
    refine h1 ?_
    calc !![a, b; c, d] = P⁻¹.val * (P.val * !![a, b; c, d] * P⁻¹.val) * P.val := by
          rw [mul_assoc P.val, ← mul_assoc P⁻¹.val, P.inv_mul, one_mul, mul_assoc, P.inv_mul,
            mul_one]
      _ = 1 := by rw [hT, mul_one, P.inv_mul]
  · exact hT

/-- Section 9.1, case `k = 2`: an involution in `GL_2(ℤ)` that is not the identity and fixes a
nonzero vector is conjugate to `diag(1, -1)` or to the exchange of the two coordinates. -/
theorem sec_9_1_involutions_proof (M : Matrix (Fin 2) (Fin 2) ℤ) (h2 : M * M = 1) (h1 : M ≠ 1)
    (v : Fin 2 → ℤ) (hv : v ≠ 0) (hfix : M.mulVec v = v) :
    ∃ P : Matrix.GeneralLinearGroup (Fin 2) ℤ,
      P.val * M * P⁻¹.val = !![1, 0; 0, -1] ∨ P.val * M * P⁻¹.val = !![0, 1; 1, 0] := by
  obtain ⟨P, n, hP⟩ := invol_triangular M h2 h1 v hv hfix
  have hconj : ∀ R : Matrix.GeneralLinearGroup (Fin 2) ℤ,
      (R * P).val * M * (R * P)⁻¹.val = R.val * !![1, n; 0, -1] * R⁻¹.val := by
    intro R
    rw [← hP, mul_inv_rev, Units.val_mul, Units.val_mul]
    simp only [mul_assoc]
  rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · refine ⟨invol_unit 1 k 0 1 (by ring) * P, Or.inl ((hconj _).trans ?_)⟩
    change !![1, k; 0, 1] * !![1, 2 * k; 0, -1] * !![1, -k; -0, 1] = _
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    exact invol_congr (by ring) (by ring) (by ring) (by ring)
  · refine ⟨invol_unit 1 k 1 (k + 1) (by ring) * P, Or.inr ((hconj _).trans ?_)⟩
    change !![1, k; 1, k + 1] * !![1, 2 * k + 1; 0, -1] * !![k + 1, -k; -1, 1] = _
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    exact invol_congr (by ring) (by ring) (by ring) (by ring)

end NECRigidity
