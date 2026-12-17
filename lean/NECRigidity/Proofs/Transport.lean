-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NECRigidity.Proofs.Completion

/-!
# Transport of subgroups through a profinite isomorphism

For any finite-index subgroup the map on completions embeds its completion onto its
closure. Pulling a finite quotient back along a given isomorphism of completions
therefore matches the completions of the preimages of *all* subgroups of that quotient.
-/

public section
namespace NECRigidity
namespace Deck

variable {G : Type} [Group G]

/-- The core in the ambient group is small enough to detect any prescribed finite
quotient of a finite-index subgroup. -/
private theorem small_normal (K : Subgroup G) [K.FiniteIndex] (N : FiniteIndexNormalSubgroup K) :
    ∃ M : FiniteIndexNormalSubgroup G, ∀ x : K, (x : G) ∈ M.toSubgroup → x ∈ N.toSubgroup := by
  let L := N.toSubgroup.map K.subtype
  have : L.FiniteIndex := by
    refine ⟨?_⟩
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := N.toSubgroup))
      (Subgroup.FiniteIndex.index_ne_zero (H := K))
  refine ⟨FiniteIndexNormalSubgroup.ofSubgroup L.normalCore, fun x hx => ?_⟩
  obtain ⟨y, hy, he⟩ := Subgroup.mem_map.mp (L.normalCore_le hx)
  exact (K.subtype_injective he) ▸ hy

private theorem inclusion_injective (K : Subgroup G) [K.FiniteIndex]
    (j : Completion K →ₜ* Completion G)
    (hj : ∀ x : K, j (toCompletion K x) = toCompletion G x) : Function.Injective j := by
  rw [injective_iff_map_eq_one]
  intro y hy
  refine compl_ext fun N => ?_
  rw [map_one]
  obtain ⟨M, hM⟩ := small_normal K N
  let _ : TopologicalSpace (K ⧸ N.toSubgroup) := ⊥
  let _ : TopologicalSpace (G ⧸ M.toSubgroup) := ⊥
  have _ : DiscreteTopology (K ⧸ N.toSubgroup) := ⟨rfl⟩
  have _ : DiscreteTopology (G ⧸ M.toSubgroup) := ⟨rfl⟩
  have ht : complProj M (j y) = 1 → complProj N y = 1 := by
    refine (compl_denseRange_eta K).induction_on
      (p := fun z => complProj M (j z) = 1 → complProj N z = 1) y ?_ ?_
    · refine isClosed_imp ?_ (isClosed_eq (complProj_continuous N) continuous_const)
      exact (isOpen_discrete {1}).preimage ((complProj_continuous M).comp j.continuous_toFun)
    · intro x hx
      rw [hj] at hx
      exact (QuotientGroup.eq_one_iff x).mpr (hM x ((QuotientGroup.eq_one_iff (x : G)).mp hx))
  exact ht (by rw [hy, map_one])

/-- Completion of a finite-index subgroup identifies with its closure, by the
continuous extension of the inclusion. -/
theorem completion_inclusion (K : Subgroup G) [K.FiniteIndex] :
    ∃ j : Completion K →ₜ* Completion G, Function.Injective j ∧
      (∀ x : K, j (toCompletion K x) = toCompletion G x) ∧
      Set.range j = closure (toCompletion G '' (K : Set G)) := by
  obtain ⟨j, hj⟩ := compl_exists_lift (Completion G) ((toCompletion G).comp K.subtype)
  refine ⟨j, inclusion_injective K j hj, hj, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z, rfl⟩
    refine (compl_denseRange_eta K).induction_on
      (p := fun y => j y ∈ closure (toCompletion G '' (K : Set G))) z
      (isClosed_closure.preimage j.continuous_toFun) ?_
    intro x
    exact subset_closure ⟨x, x.property, (hj x).symm⟩
  · refine closure_minimal ?_ (isCompact_range j.continuous_toFun).isClosed
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨toCompletion K ⟨x, hx⟩, hj ⟨x, hx⟩⟩

variable {D : Type} [Group D]

/-- A preimage under a map to a discrete group has precisely the expected
closure in the completion. -/
theorem preimage_closure [TopologicalSpace D] [DiscreteTopology D]
    (p : G →* D) (P : Completion G →ₜ* D)
    (hp : ∀ x, P (toCompletion G x) = p x) (B : Subgroup D) :
    closure (toCompletion G '' (B.comap p : Set G)) = P ⁻¹' (B : Set D) := by
  refine Set.Subset.antisymm (closure_minimal ?_
    ((isClosed_discrete (B : Set D)).preimage P.continuous_toFun)) ?_
  · rintro _ ⟨x, hx, rfl⟩
    change P (toCompletion G x) ∈ B
    rw [hp]
    exact hx
  · intro y
    refine (compl_denseRange_eta G).induction_on
      (p := fun z => P z ∈ B → z ∈ closure (toCompletion G '' (B.comap p : Set G))) y ?_ ?_
    · exact isClosed_imp ((isOpen_discrete (B : Set D)).preimage P.continuous_toFun)
        isClosed_closure
    · intro x hx
      rw [hp] at hx
      exact subset_closure ⟨x, hx, rfl⟩

variable {Λ Γ : Type} [Group Λ] [Group Γ]

/-- Restrict a profinite isomorphism to matching closures. The isomorphism
of subgroup completions makes the square with the two inclusions commute. -/
theorem matching_completions (φ : Completion Λ ≃ₜ* Completion Γ)
    (H : Subgroup Λ) (S : Subgroup Γ) [H.FiniteIndex] [S.FiniteIndex]
    (h : φ '' closure (toCompletion Λ '' (H : Set Λ)) = closure (toCompletion Γ '' (S : Set Γ))) :
    ∃ (i : Completion H →ₜ* Completion Λ)
      (j : Completion S →ₜ* Completion Γ)
      (e : Completion H ≃ₜ* Completion S),
      Function.Injective i ∧ Function.Injective j ∧
      (∀ x : H, i (toCompletion H x) = toCompletion Λ x) ∧
      (∀ y : S, j (toCompletion S y) = toCompletion Γ y) ∧ ∀ z, j (e z) = φ (i z) := by
  obtain ⟨i, hi, hηi, hri⟩ := completion_inclusion H
  obtain ⟨j, hj, hηj, hrj⟩ := completion_inclusion S
  rw [← hri, ← hrj] at h
  have hex : ∀ z : Completion H, ∃ w : Completion S, j w = φ (i z) := by
    intro z
    change φ (i z) ∈ Set.range j
    rw [← h]
    exact ⟨i z, ⟨z, rfl⟩, rfl⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro z z' hh
    exact hi (φ.injective (by rw [← hf, ← hf, hh]))
  have hsurj : Function.Surjective f := by
    intro w
    have hm : j w ∈ φ '' Set.range i := h.symm ▸ (Set.mem_range_self (f := j) w)
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := hm
    exact ⟨z, hj ((hf z).trans hz)⟩
  have hcont : Continuous f := by
    rw [(j.continuous_toFun.isClosedEmbedding hj).isEmbedding.continuous_iff]
    have heq : j ∘ f = φ ∘ i := funext hf
    change Continuous (j ∘ f)
    rw [heq]
    exact φ.continuous.comp i.continuous_toFun
  let e := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hcont
  have hmul (x y : Completion H) : f (x * y) = f x * f y := by
    apply hj
    rw [map_mul j, hf, hf, hf, map_mul i, map_mul φ]
  exact ⟨i, j, { e with map_mul' := hmul }, hi, hj, hηi, hηj, hf⟩

/-- Matching closures of finite-index subgroups imply the same finite quotients. -/
theorem matching_quotients (φ : Completion Λ ≃ₜ* Completion Γ)
    (H : Subgroup Λ) (S : Subgroup Γ) [H.FiniteIndex] [S.FiniteIndex]
    (h : φ '' closure (toCompletion Λ '' (H : Set Λ)) = closure (toCompletion Γ '' (S : Set Γ))) :
    SameFiniteQuotients H S := by
  obtain ⟨_, _, e, _⟩ := matching_completions φ H S h
  exact fun Q _ _ => ⟨compl_backward e Q, compl_backward e.symm Q⟩

end Deck

/-- Pull back a finite quotient along an arbitrary profinite isomorphism. All its
subgroups have matched preimages, both on closures and on finite quotients. -/
theorem transport_proof {Λ Γ D : Type} [Group Λ] [Group Γ] [Group D] [Finite D]
    (φ : Completion Λ ≃ₜ* Completion Γ) (q : Γ →* D) (hq : Function.Surjective q) :
    ∃ p : Λ →* D, Function.Surjective p ∧ ∀ B : Subgroup D,
      φ '' closure (toCompletion Λ '' (B.comap p : Set Λ)) = closure (toCompletion Γ '' (B.comap q : Set Γ)) ∧
      SameFiniteQuotients (B.comap p) (B.comap q) := by
  let _ : TopologicalSpace D := ⊥
  have _ : DiscreteTopology D := ⟨rfl⟩
  obtain ⟨Q, hQ⟩ := compl_exists_lift_finite q
  let P : Completion Λ →ₜ* D :=
    { Q.toMonoidHom.comp φ.toMulEquiv.toMonoidHom with
      continuous_toFun := Q.continuous_toFun.comp φ.continuous }
  let p := P.toMonoidHom.comp (toCompletion Λ)
  have hQs : Function.Surjective Q := by
    intro d
    obtain ⟨x, rfl⟩ := hq d
    exact ⟨toCompletion Γ x, hQ x⟩
  have hd : DenseRange p := (hQs.comp φ.surjective).denseRange.comp
    (compl_denseRange_eta Λ) (Q.continuous_toFun.comp φ.continuous)
  refine ⟨p, Set.range_eq_univ.mp (dense_discrete.mp hd), fun B => ?_⟩
  have hmatch : φ '' closure (toCompletion Λ '' (B.comap p : Set Λ)) =
      closure (toCompletion Γ '' (B.comap q : Set Γ)) := by
    rw [Deck.preimage_closure p P (fun _ => rfl), Deck.preimage_closure q Q hQ]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      obtain ⟨x, rfl⟩ := φ.surjective y
      exact ⟨x, hy, rfl⟩
  exact ⟨hmatch, Deck.matching_quotients φ _ _ hmatch⟩

/-- For finitely generated groups with the same finite quotients, match an arbitrary
finite quotient and all preimages of its subgroups. -/
theorem transport_quotient {Λ Γ : Type} [Group Λ] [Group Γ] (hΛ : Group.FG Λ) (hΓ : Group.FG Γ)
    (h : SameFiniteQuotients Λ Γ) {D : Type} [Group D] [Finite D]
    (q : Γ →* D) (hq : Function.Surjective q) :
    ∃ p : Λ →* D, Function.Surjective p ∧ ∀ B : Subgroup D,
      SameFiniteQuotients (B.comap p) (B.comap q) := by
  obtain ⟨φ⟩ := compl_forward hΛ hΓ h
  obtain ⟨p, hp, he⟩ := transport_proof φ q hq
  exact ⟨p, hp, fun B => (he B).2⟩

end NECRigidity
