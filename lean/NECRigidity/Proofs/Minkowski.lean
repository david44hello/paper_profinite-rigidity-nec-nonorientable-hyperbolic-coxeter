-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Positivity

/-!
# The kernel of reduction modulo 3

* Minkowski's theorem: the kernel of `GL_d(ℤ) → GL_d(ℤ/3ℤ)` is torsion-free.
* Over `ℤ/3ℤ`, the identity does not multiply a nonzero bilinear pairing by `-1`.

For Minkowski's theorem, let `(1 + N) ^ n = 1` with `n` prime to `3` or `n = 3`, and let `3` divide
`N`. The binomial expansion shows that if `3 ^ (k + 1)` divides `N`, then `3 ^ (k + 2)` divides `N`.
Hence `N = 0`.
-/

@[expose] public section

namespace NECRigidity

/-- The binomial expansion to first order. -/
theorem mink_one_add_pow {R : Type*} [Ring R] (N : R) (n : ℕ) :
    ∃ Z : R, (1 + N) ^ n = 1 + n * N + N * N * Z := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨Z, hZ⟩ := ih
    refine ⟨Z + n + Z * N, ?_⟩
    have hcomm : (n : R) * N * N = N * N * n := by
      rw [mul_assoc, (Nat.cast_commute n (N * N)).eq]
    rw [pow_succ, hZ]
    push_cast
    calc (1 + (n : R) * N + N * N * Z) * (1 + N)
        = 1 + (n + 1) * N + (N * N * Z + n * N * N + N * N * (Z * N)) := by noncomm_ring
      _ = 1 + (n + 1) * N + N * N * (Z + n + Z * N) := by rw [hcomm]; noncomm_ring

/-- An integer matrix that is divisible by every power of `3` is zero. -/
theorem mink_eq_zero {d : ℕ} {N : Matrix (Fin d) (Fin d) ℤ}
    (h : ∀ k : ℕ, ∃ C : Matrix (Fin d) (Fin d) ℤ, N = (3 ^ (k + 1) : ℤ) • C) : N = 0 := by
  ext i j
  refine Int.eq_zero_of_abs_lt_dvd (m := 3 ^ ((N i j).natAbs + 1)) ?_ ?_
  · obtain ⟨C, hC⟩ := h (N i j).natAbs
    exact ⟨C i j, by conv_lhs => rw [hC, Matrix.smul_apply, smul_eq_mul]⟩
  · have hlt : (N i j).natAbs < 3 ^ ((N i j).natAbs + 1) :=
      (Nat.lt_succ_self _).trans (Nat.lt_pow_self (by norm_num))
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hlt

/-- A matrix with all entries divisible by `3` is `3` times a matrix. -/
theorem mink_exists_smul {d : ℕ} {C : Matrix (Fin d) (Fin d) ℤ} (h : ∀ i j, (3 : ℤ) ∣ C i j) :
    ∃ D : Matrix (Fin d) (Fin d) ℤ, C = (3 : ℤ) • D := by
  choose D hD using h
  exact ⟨Matrix.of D, by ext i j; exact hD i j⟩

/-- If `n` is prime to `3`, `3 ∣ N` and `(1 + N) ^ n = 1`, then `N = 0`. -/
theorem mink_of_coprime {d n : ℕ} (hn : ¬ 3 ∣ n) {N : Matrix (Fin d) (Fin d) ℤ}
    (h3 : ∃ C : Matrix (Fin d) (Fin d) ℤ, N = (3 : ℤ) • C) (hpow : (1 + N) ^ n = 1) : N = 0 := by
  obtain ⟨Z, hZ⟩ := mink_one_add_pow N n
  have hsum : (n : ℤ) • N + N * N * Z = 0 := by
    rw [hpow, add_assoc, left_eq_add] at hZ
    rw [← hZ, zsmul_eq_mul, Int.cast_natCast]
  refine mink_eq_zero fun k => ?_
  induction k with
  | zero => simpa using h3
  | succ k ih =>
    obtain ⟨C, hC⟩ := ih
    have hdvd : ∀ i j, (3 : ℤ) ∣ C i j := by
      intro i j
      have hmat : (3 ^ (k + 1) : ℤ) • ((n : ℤ) • C + (3 : ℤ) • (3 ^ k : ℤ) • (C * C * Z)) = 0 := by
        rw [← hsum, hC]
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
        congr 2 <;> ring
      have hentry := congrFun (congrFun hmat i) j
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul] at hentry
      have hzero := (mul_eq_zero.1 hentry).resolve_left (by positivity)
      have hmul : (3 : ℤ) ∣ n * C i j :=
        ⟨-(3 ^ k * (C * C * Z) i j), by linear_combination hzero⟩
      exact (Int.prime_three.dvd_or_dvd hmul).resolve_left fun hdiv => hn (by exact_mod_cast hdiv)
    obtain ⟨D, rfl⟩ := mink_exists_smul hdvd
    exact ⟨D, by rw [hC, smul_smul]; congr 1⟩

/-- If `3 ∣ N` and `(1 + N) ^ 3 = 1`, then `N = 0`. -/
theorem mink_of_cube {d : ℕ} {N : Matrix (Fin d) (Fin d) ℤ}
    (h3 : ∃ C : Matrix (Fin d) (Fin d) ℤ, N = (3 : ℤ) • C) (hpow : (1 + N) ^ 3 = 1) : N = 0 := by
  have hsum : (3 : ℤ) • N + (3 : ℤ) • (N * N) + N * N * N = 0 := by
    have hexp : (1 + N) ^ 3 = 1 + ((3 : ℤ) • N + (3 : ℤ) • (N * N) + N * N * N) := by
      noncomm_ring
    rw [hpow, left_eq_add] at hexp
    exact hexp
  refine mink_eq_zero fun k => ?_
  induction k with
  | zero => simpa using h3
  | succ k ih =>
    obtain ⟨C, hC⟩ := ih
    have hdvd : ∀ i j, (3 : ℤ) ∣ C i j := by
      intro i j
      have hmat : (3 ^ (k + 2) : ℤ) •
          (C + (3 : ℤ) • (3 ^ k : ℤ) • (C * C) +
            (3 : ℤ) • (3 ^ (2 * k) : ℤ) • (C * C * C)) = 0 := by
        rw [← hsum, hC]
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
        congr 2
        · congr 1; ring
        · congr 1; ring
        · ring
      have hentry := congrFun (congrFun hmat i) j
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul] at hentry
      have hzero := (mul_eq_zero.1 hentry).resolve_left (by positivity)
      exact ⟨-(3 ^ k * (C * C) i j + 3 ^ (2 * k) * (C * C * C) i j), by
        linear_combination hzero⟩
    obtain ⟨D, rfl⟩ := mink_exists_smul hdvd
    exact ⟨D, by rw [hC, smul_smul]; congr 1⟩

/-- If `3 ∣ N` and `(1 + N) ^ n = 1` with `n > 0`, then `N = 0`. -/
theorem mink_of_pow_eq_one {d : ℕ} {N : Matrix (Fin d) (Fin d) ℤ}
    (h3 : ∃ C : Matrix (Fin d) (Fin d) ℤ, N = (3 : ℤ) • C) (n : ℕ) (hn : 0 < n)
    (hpow : (1 + N) ^ n = 1) : N = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hdiv : 3 ∣ n
    · obtain ⟨m, rfl⟩ := hdiv
      refine ih m (by omega) (by omega) ?_
      obtain ⟨Z, hZ⟩ := mink_one_add_pow N m
      obtain ⟨C, hC⟩ := h3
      have hpow_sub : (1 + N) ^ m = 1 + ((1 + N) ^ m - 1) := by abel
      have hzero : (1 + N) ^ m - 1 = 0 := by
        refine mink_of_cube ⟨(m : Matrix (Fin d) (Fin d) ℤ) * C + C * N * Z, ?_⟩ ?_
        · rw [hZ, hC]
          simp only [smul_mul_assoc, mul_smul_comm, smul_add]
          abel
        · rw [← hpow_sub, ← pow_mul, mul_comm, hpow]
      exact sub_eq_zero.1 hzero
    · exact mink_of_coprime hdiv h3 hpow

/-- Minkowski's theorem: the kernel of `GL_d(ℤ) → GL_d(ℤ/3ℤ)` is torsion-free. -/
theorem minkowski_mod_three_proof (d : ℕ) (A : Matrix.GeneralLinearGroup (Fin d) ℤ)
    (hA : IsOfFinOrder A)
    (h3 : Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 3)) A = 1) : A = 1 := by
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 hA
  have hadd : 1 + (A.val - 1) = A.val := by abel
  have hval : (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 3)) A).val =
      (1 : Matrix (Fin d) (Fin d) (ZMod 3)) := by rw [h3, Units.val_one]
  have hdvd : ∀ i j, (3 : ℤ) ∣ (A.val - 1) i j := by
    intro i j
    have hentry : ((A.val i j : ℤ) : ZMod 3) = (1 : Matrix (Fin d) (Fin d) (ZMod 3)) i j :=
      congrFun (congrFun hval i) j
    rw [← Nat.cast_ofNat (R := ℤ), ← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply,
      Int.cast_sub, hentry, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hzero : A.val - 1 = 0 := by
    refine mink_of_pow_eq_one (mink_exists_smul hdvd) n hn ?_
    rw [hadd]
    exact (Units.val_pow_eq_pow_val A n).symm.trans (congrArg Units.val hpow)
  exact Units.ext (sub_eq_zero.1 hzero)

/-- Lemma 8.1, orientation-reversing step, linear algebra: over `ℤ/3ℤ`, a linear map that multiplies
a nonzero bilinear pairing by `-1` is not the identity. -/
theorem lemma_8_1_reversing_proof {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    (B : V →ₗ[ZMod 3] V →ₗ[ZMod 3] ZMod 3) (hB : B ≠ 0) (f : V →ₗ[ZMod 3] V)
    (hf : ∀ x y, B (f x) (f y) = -B x y) : f ≠ LinearMap.id := by
  rintro rfl
  have hself : ∀ z : ZMod 3, z = -z → z = 0 := by decide
  exact hB (LinearMap.ext₂ fun x y => hself _ (hf x y))

end NECRigidity
