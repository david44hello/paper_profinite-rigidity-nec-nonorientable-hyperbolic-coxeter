-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Tactic.Ring
public import NECRigidity.Defs.Basic

/-!
# Finite quotients determine the abelianization

A finitely generated abelian group is `ℤ^r × T` with `T` finite. Let `N` be a positive multiple of
`|T|`. Its largest quotient of exponent `N ^ 2` is `(ℤ/N²)^r × T`. The order of this quotient gives
`r`, and `T` is the kernel of `x ↦ x ^ N` modulo the image of `x ↦ x ^ N`.
-/

@[expose] public section

namespace NECRigidity

open Multiplicative

section Reduction

variable {I : Type} {T : Type} [CommGroup T]

/-- Reduction modulo `n` of the free part. -/
def ab_reduce (I T : Type) [CommGroup T] (n : ℕ) :
    (I → Multiplicative ℤ) × T →* (I → Multiplicative (ZMod n)) × T :=
  MonoidHom.mk' (fun x => (fun i => ofAdd ((toAdd (x.1 i) : ℤ) : ZMod n), x.2))
    fun x y => by
      apply Prod.ext
      · funext i
        change ofAdd (((toAdd (x.1 i) + toAdd (y.1 i) : ℤ) : ZMod n)) = _
        rw [Int.cast_add]
        rfl
      · rfl

theorem ab_reduce_onto (n : ℕ) : Function.Surjective (ab_reduce I T n) := by
  rintro ⟨v, t⟩
  choose w hw using fun i => ZMod.intCast_surjective (toAdd (v i))
  refine ⟨(fun i => ofAdd (w i), t), Prod.ext ?_ rfl⟩
  funext i
  exact congrArg ofAdd (hw i)

theorem ab_reduce_kernel {n : ℕ} (x : (I → Multiplicative ℤ) × T)
    (hx : ab_reduce I T n x = 1) : ∃ y : (I → Multiplicative ℤ) × T, y ^ n = x := by
  have hdiv : ∀ i, (n : ℤ) ∣ toAdd (x.1 i) := fun i =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (congrArg (fun z => toAdd (z.1 i)) hx)
  choose w hw using hdiv
  refine ⟨(fun i => ofAdd (w i), 1), Prod.ext ?_ ?_⟩
  · funext i
    change ofAdd (w i) ^ n = x.1 i
    rw [← ofAdd_nsmul, nsmul_eq_mul, ← hw]
    rfl
  · change (1 : T) ^ n = _
    rw [one_pow]
    exact (congrArg Prod.snd hx).symm

theorem ab_reduced_exponent {n : ℕ} (hn : Nat.card T ∣ n)
    (x : (I → Multiplicative (ZMod n)) × T) : x ^ n = 1 := by
  apply Prod.ext
  · funext i
    change ofAdd (toAdd (x.1 i)) ^ n = ofAdd (0 : ZMod n)
    rw [← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · change x.2 ^ n = 1
    obtain ⟨k, rfl⟩ := hn
    rw [pow_mul, pow_card_eq_one', one_pow]

theorem ab_reduced_size (I T : Type) [CommGroup T] [Finite I] (n : ℕ) :
    Nat.card ((I → Multiplicative (ZMod n)) × T) = n ^ Nat.card I * Nat.card T := by
  rw [Nat.card_prod, Nat.card_fun, Nat.card_congr (toAdd : Multiplicative (ZMod n) ≃ _),
    Nat.card_zmod]

/-- Every quotient of exponent `n` of `ℤ^I × T` is a quotient of `(ℤ/n)^I × T`. -/
theorem ab_quotient_factor {n : ℕ} {Q : Type} [Group Q] (f : (I → Multiplicative ℤ) × T →* Q)
    (hf : Function.Surjective f) (hQ : ∀ q : Q, q ^ n = 1) :
    ∃ g : (I → Multiplicative (ZMod n)) × T →* Q, Function.Surjective g := by
  have hk : (ab_reduce I T n).ker ≤ f.ker := by
    intro x hx
    obtain ⟨y, rfl⟩ := ab_reduce_kernel x (MonoidHom.mem_ker.mp hx)
    exact MonoidHom.mem_ker.mpr (by rw [map_pow, hQ])
  refine ⟨(ab_reduce I T n).liftOfSurjective (ab_reduce_onto n) ⟨f, hk⟩, fun q => ?_⟩
  obtain ⟨x, rfl⟩ := hf q
  exact ⟨ab_reduce I T n x, MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨f, hk⟩ x⟩

end Reduction

/-- The kernel of `x ↦ x ^ N` modulo the image of `x ↦ x ^ N`. -/
abbrev ab_torsionPart (G : Type) [CommGroup G] (N : ℕ) : Type :=
  (powMonoidHom N : G →* G).ker ⧸
    (powMonoidHom N : G →* G).range.subgroupOf (powMonoidHom N : G →* G).ker

/-- An isomorphism induces an isomorphism of the groups `ab_torsionPart`. -/
theorem ab_torsionPart_congr {G H : Type} [CommGroup G] [CommGroup H] (e : G ≃* H) (N : ℕ) :
    Nonempty (ab_torsionPart G N ≃* ab_torsionPart H N) := by
  let e' : (powMonoidHom N : G →* G).ker ≃* (powMonoidHom N : H →* H).ker :=
    { toFun := fun x => ⟨e x.1, by
        have hx : x.1 ^ N = 1 := x.2
        change e x.1 ^ N = 1
        rw [← map_pow, hx, map_one]⟩
      invFun := fun y => ⟨e.symm y.1, by
        have hy : y.1 ^ N = 1 := y.2
        change e.symm y.1 ^ N = 1
        rw [← map_pow, hy, map_one]⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_mul' := fun x y => Subtype.ext (map_mul e x.1 y.1) }
  refine ⟨QuotientGroup.congr _ _ e' ?_⟩
  ext y
  constructor
  · rintro ⟨x, ⟨z, hz⟩, rfl⟩
    refine ⟨e z, ?_⟩
    change e z ^ N = e x.1
    rw [← map_pow]
    exact congrArg e hz
  · rintro ⟨z, hz⟩
    refine ⟨e'.symm y, ⟨e.symm z, ?_⟩, e'.apply_symm_apply y⟩
    change e.symm z ^ N = e.symm y.1
    rw [← map_pow]
    exact congrArg e.symm hz

/-- In `ℤ/N²`, every element that is killed by `N` is a multiple of `N`. -/
theorem ab_zmod_sq {N : ℕ} (hN : 0 < N) (a : ZMod (N ^ 2)) (ha : (N : ZMod (N ^ 2)) * a = 0) :
    ∃ b : ZMod (N ^ 2), (N : ZMod (N ^ 2)) * b = a := by
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective a
  have hdvd : ((N ^ 2 : ℕ) : ℤ) ∣ (N : ℤ) * m := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact ha
  have hdvd' : (N : ℤ) ∣ m := by
    have h : (N : ℤ) * N ∣ N * m := by
      rwa [Nat.cast_pow, pow_two] at hdvd
    exact Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hN.ne') h
  obtain ⟨k, rfl⟩ := hdvd'
  exact ⟨(k : ZMod (N ^ 2)), by push_cast; rfl⟩

/-- `T` is recovered from `(ℤ/N²)^I × T`, if `|T|` divides `N`. -/
theorem ab_torsionPart_reduced (I T : Type) [CommGroup T] {N : ℕ} (hN : 0 < N)
    (hT : Nat.card T ∣ N) :
    Nonempty (ab_torsionPart ((I → Multiplicative (ZMod (N ^ 2))) × T) N ≃* T) := by
  have hpow : ∀ t : T, t ^ N = 1 := by
    obtain ⟨k, rfl⟩ := hT
    exact fun t => by rw [pow_mul, pow_card_eq_one', one_pow]
  let G := (I → Multiplicative (ZMod (N ^ 2))) × T
  let pr : (powMonoidHom N : G →* G).ker →* T :=
    (MonoidHom.snd _ _).comp (powMonoidHom N : G →* G).ker.subtype
  have hpr : Function.Surjective pr := fun t =>
    ⟨⟨(1, t), Prod.ext (one_pow N) (hpow t)⟩, rfl⟩
  have hker : (powMonoidHom N : G →* G).range.subgroupOf (powMonoidHom N : G →* G).ker =
      pr.ker := by
    ext x
    constructor
    · rintro ⟨z, hz⟩
      change x.1.2 = 1
      have h2 : z.2 ^ N = x.1.2 := congrArg Prod.snd hz
      rw [← h2, hpow]
    · intro hx
      have hx2 : x.1.2 = 1 := hx
      have hx1 : ∀ i, (N : ZMod (N ^ 2)) * toAdd (x.1.1 i) = 0 := fun i => by
        have h := congrArg (fun z : G => toAdd (z.1 i)) (MonoidHom.mem_ker.mp x.2)
        rw [← nsmul_eq_mul]
        exact h
      choose w hw using fun i => ab_zmod_sq hN _ (hx1 i)
      refine ⟨(fun i => ofAdd (w i), 1), Prod.ext ?_ ?_⟩
      · funext i
        change ofAdd (w i) ^ N = x.1.1 i
        rw [← ofAdd_nsmul, nsmul_eq_mul, hw]
        rfl
      · change (1 : T) ^ N = x.1.2
        rw [one_pow, hx2]
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective pr hpr)⟩

theorem ab_decompose (G : Type) [CommGroup G] [Group.FG G] :
    ∃ (I T : Type) (_ : Fintype I) (_ : CommGroup T) (_ : Finite T),
      Nonempty (G ≃* (I → Multiplicative ℤ) × T) := by
  obtain ⟨ι, j, fι, fj, p, hp, e, he⟩ :=
    CommGroup.equiv_free_prod_prod_multiplicative_zmod G
  have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  exact ⟨j, (i : ι) → Multiplicative (ZMod (p i ^ e i)), fj, inferInstance,
    inferInstance, he⟩

/-- Two groups `ℤ^I × T` and `ℤ^J × S`, with `T` and `S` finite, that have the same finite abelian
quotients are isomorphic. -/
theorem ab_recognize {I J T S : Type} [Finite I] [Finite J] [CommGroup T] [CommGroup S]
    [Finite T] [Finite S]
    (h : ∀ (Q : Type) [CommGroup Q] [Finite Q],
      IsQuotientOf Q ((I → Multiplicative ℤ) × T) ↔
        IsQuotientOf Q ((J → Multiplicative ℤ) × S)) :
    Nonempty ((I → Multiplicative ℤ) × T ≃* (J → Multiplicative ℤ) × S) := by
  obtain ⟨N, hN, hTN, hSN⟩ : ∃ N : ℕ, 1 < N ∧ Nat.card T ∣ N ∧ Nat.card S ∣ N := by
    have ht : 0 < Nat.card T := Nat.card_pos
    have hs : 0 < Nat.card S := Nat.card_pos
    refine ⟨Nat.card T * Nat.card S * 2, ?_, ?_, ?_⟩
    · have := Nat.mul_pos ht hs
      omega
    · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hN0 : 0 < N := by omega
  have : NeZero (N ^ 2) := ⟨(pow_pos hN0 2).ne'⟩
  have hdvd : N ∣ N ^ 2 := dvd_pow_self N two_ne_zero
  obtain ⟨f, hf⟩ := (h _).mp ⟨ab_reduce I T (N ^ 2), ab_reduce_onto _⟩
  obtain ⟨f', hf'⟩ := ab_quotient_factor f hf (ab_reduced_exponent (hTN.trans hdvd))
  obtain ⟨g, hg⟩ := (h _).mpr ⟨ab_reduce J S (N ^ 2), ab_reduce_onto _⟩
  obtain ⟨g', hg'⟩ := ab_quotient_factor g hg (ab_reduced_exponent (hSN.trans hdvd))
  have hcard := le_antisymm (Nat.card_le_card_of_surjective g' hg')
    (Nat.card_le_card_of_surjective f' hf')
  have hbij : Function.Bijective f' :=
    (Nat.bijective_iff_surjective_and_card f').mpr ⟨hf', hcard⟩
  obtain ⟨eT⟩ := ab_torsionPart_reduced I T hN0 hTN
  obtain ⟨eS⟩ := ab_torsionPart_reduced J S hN0 hSN
  obtain ⟨eG⟩ := ab_torsionPart_congr (MulEquiv.ofBijective f' hbij) N
  let eTS : T ≃* S := eT.symm.trans (eG.symm.trans eS)
  rw [ab_reduced_size, ab_reduced_size, Nat.card_congr eTS.toEquiv] at hcard
  have hrank : Nat.card I = Nat.card J :=
    (Nat.pow_right_injective (Nat.one_lt_pow two_ne_zero hN)
      (Nat.eq_of_mul_eq_mul_right Nat.card_pos hcard)).symm
  obtain ⟨eIJ⟩ := Finite.card_eq.mp hrank
  exact ⟨(MulEquiv.arrowCongr eIJ (MulEquiv.refl (Multiplicative ℤ))).prodCongr eTS⟩

/-- A commutative group is a quotient of `G` if and only if it is a quotient of `Gᵃᵇ`. -/
theorem ab_quotient_iff (Q G : Type) [CommGroup Q] [Group G] :
    IsQuotientOf Q (Abelianization G) ↔ IsQuotientOf Q G := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f.comp Abelianization.of, hf.comp (QuotientGroup.mk'_surjective _)⟩
  · rintro ⟨f, hf⟩
    refine ⟨Abelianization.lift f, fun q => ?_⟩
    obtain ⟨x, rfl⟩ := hf q
    exact ⟨Abelianization.of x, Abelianization.lift_apply_of f x⟩

theorem ab_quotient_congr (Q : Type) {G H : Type} [Group Q] [Group G] [Group H] (e : G ≃* H) :
    IsQuotientOf Q G ↔ IsQuotientOf Q H :=
  ⟨fun ⟨f, hf⟩ => ⟨f.comp e.symm.toMonoidHom, hf.comp e.symm.surjective⟩,
    fun ⟨f, hf⟩ => ⟨f.comp e.toMonoidHom, hf.comp e.surjective⟩⟩

theorem prop_8_3_abelianization_proof (Λ Γ : Type) [Group Λ] [Group Γ] (hΛ : Group.FG Λ)
    (hΓ : Group.FG Γ) (h : SameFiniteQuotients Λ Γ) :
    Nonempty (Abelianization Λ ≃* Abelianization Γ) := by
  have : Group.FG (Abelianization Λ) :=
    Group.fg_of_surjective (f := Abelianization.of) (QuotientGroup.mk'_surjective _)
  have : Group.FG (Abelianization Γ) :=
    Group.fg_of_surjective (f := Abelianization.of) (QuotientGroup.mk'_surjective _)
  obtain ⟨I, T, _, _, _, ⟨eΛ⟩⟩ := ab_decompose (Abelianization Λ)
  obtain ⟨J, S, _, _, _, ⟨eΓ⟩⟩ := ab_decompose (Abelianization Γ)
  obtain ⟨e⟩ := ab_recognize (I := I) (J := J) (T := T) (S := S) fun Q _ _ => by
    rw [← ab_quotient_congr Q eΛ, ← ab_quotient_congr Q eΓ, ab_quotient_iff, ab_quotient_iff]
    exact h Q
  exact ⟨eΛ.trans (e.trans eΓ.symm)⟩

end NECRigidity
