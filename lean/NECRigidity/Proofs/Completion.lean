-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
public import NECRigidity.Defs.Basic
public import NECRigidity.Defs.Completion

/-!
# Finite quotients and profinite completions

Two finitely generated groups have the same finite quotients if and only if their profinite
completions are isomorphic as topological groups.

* If the finite quotients agree, then for every finite-index normal subgroup `N` of `Γ` the set of
  surjections `Λ → Γ ⧸ N` is finite and nonempty. By compactness there is a compatible family of
  surjections, which gives a continuous surjection from the completion of `Λ` onto that of `Γ`, and
  likewise in the other direction.
* A continuous surjective endomorphism of the completion of a finitely generated group is injective,
  because precomposition with it permutes the finite set of continuous homomorphisms to each finite
  quotient. So both surjections are isomorphisms.
* Conversely, a finite quotient of `Λ` is a continuous quotient of its completion, and the image of
  `Γ` is dense in the completion of `Γ`.
-/

@[expose] public section

namespace NECRigidity

open CategoryTheory ProfiniteGrp ProfiniteGrp.ProfiniteCompletion

theorem compl_denseRange_eta (G : Type) [Group G] : DenseRange (toCompletion G) :=
  denseRange (GrpCat.of G)

/-- The projection of the completion to a finite quotient. -/
def complProj {G : Type} [Group G] (N : FiniteIndexNormalSubgroup G) :
    Completion G →* G ⧸ N.toSubgroup where
  toFun x := x.val N
  map_one' := rfl
  map_mul' _ _ := rfl

theorem compl_ext {G : Type} [Group G] {x y : Completion G}
    (h : ∀ N, complProj N x = complProj N y) : x = y :=
  Subtype.ext (funext h)

/-- A homomorphism to a profinite group extends continuously to the completion. -/
theorem compl_exists_lift {G : Type} [Group G] (P : ProfiniteGrp.{0}) (f : G →* P) :
    ∃ F : Completion G →ₜ* P, ∀ x, F (toCompletion G x) = f x := by
  refine ⟨(lift (G := GrpCat.of G) (P := P) (GrpCat.ofHom f)).hom, fun x => ?_⟩
  have h := lift_eta (G := GrpCat.of G) (P := P) (GrpCat.ofHom f)
  exact congr($h x)

/-- A homomorphism to a finite group extends continuously to the completion. -/
theorem compl_exists_lift_finite {G Q : Type} [Group G] [Group Q] [Finite Q]
    [TopologicalSpace Q] [DiscreteTopology Q] (f : G →* Q) :
    ∃ F : Completion G →ₜ* Q, ∀ x, F (toCompletion G x) = f x :=
  compl_exists_lift (ProfiniteGrp.of Q) f

/-- Two continuous maps on the completion that agree on the group are equal. -/
theorem compl_hom_ext {G Q : Type} [Group G] [Group Q] [TopologicalSpace Q] [T2Space Q]
    {F F' : Completion G →ₜ* Q} (h : ∀ x, F (toCompletion G x) = F' (toCompletion G x)) : F = F' :=
  DFunLike.coe_injective <| (compl_denseRange_eta G).equalizer F.continuous_toFun
    F'.continuous_toFun (funext h)

/-- A finitely generated group has finitely many homomorphisms to a finite group. -/
theorem compl_finite_hom {G Q : Type} [Group G] [Group Q] [Finite Q] (hG : Group.FG G) :
    Finite (G →* Q) := by
  obtain ⟨S, hS, hfin⟩ := (Group.fg_iff (G := G)).1 hG
  have : Finite S := hfin
  refine Finite.of_injective (fun f : G →* Q => fun s : S => f s) fun f g h => ?_
  exact MonoidHom.eq_of_eqOn_dense hS fun s hs => congrFun h ⟨s, hs⟩

/-- A map into the completion whose projections to all finite quotients are surjective has dense
range. -/
theorem compl_denseRange {X G : Type} [Group G] (f : X → Completion G)
    (hf : ∀ N : FiniteIndexNormalSubgroup G, Function.Surjective fun x => complProj N (f x)) :
    DenseRange f := by
  apply dense_iff_inter_open.mpr
  rintro U ⟨s, hsO, hsv⟩ ⟨z, hz⟩
  subst hsv
  have hz' : z.val ∈ s := hz
  obtain ⟨J, t, hJ1, hJ2⟩ := isOpen_pi_iff.mp hsO _ hz'
  let M : Subgroup G := iInf fun j : J => j.val.toSubgroup
  have hM : M.Normal := Subgroup.normal_iInf_normal fun j => inferInstance
  have hMF : M.FiniteIndex := Subgroup.finiteIndex_iInf fun j => inferInstance
  let m : FiniteIndexNormalSubgroup G := { toSubgroup := M }
  obtain ⟨x, hx⟩ := hf m (complProj m z)
  refine ⟨f x, ?_, x, rfl⟩
  change (f x).val ∈ s
  apply hJ2
  intro a ha
  let g : m ⟶ a := (iInf_le (fun j : J => j.val.toSubgroup) ⟨a, ha⟩).hom
  have h1 : (f x).val a = z.val a := by
    rw [← (f x).property g, ← z.property g]
    exact congrArg _ hx
  rw [h1]
  exact (hJ1 a ha).2

/-- The map between finite quotients of a group induced by an inclusion of subgroups. -/
def complTrans {G : Type} [Group G] {N M : FiniteIndexNormalSubgroup G} (h : N ≤ M) :
    G ⧸ N.toSubgroup →* G ⧸ M.toSubgroup :=
  QuotientGroup.map N.toSubgroup M.toSubgroup (MonoidHom.id G) h

theorem complTrans_mk {G : Type} [Group G] {N M : FiniteIndexNormalSubgroup G} (h : N ≤ M)
    (x : G) : complTrans h (QuotientGroup.mk x) = QuotientGroup.mk x := rfl

theorem complTrans_surjective {G : Type} [Group G] {N M : FiniteIndexNormalSubgroup G}
    (h : N ≤ M) : Function.Surjective (complTrans h) := by
  intro y
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨QuotientGroup.mk x, rfl⟩

/-- The inverse system of surjections from `Λ` to the finite quotients of `Γ`. -/
def complSurjections (Λ Γ : Type) [Group Λ] [Group Γ] : FiniteIndexNormalSubgroup Γ ⥤ Type where
  obj N := {f : Λ →* Γ ⧸ N.toSubgroup // Function.Surjective f}
  map g := ↾fun f => ⟨(complTrans g.le).comp f.1, (complTrans_surjective g.le).comp f.2⟩
  map_id N := by
    ext f x
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (f.1 x)
    change complTrans (le_refl N) (f.1 x) = f.1 x
    rw [← hy, complTrans_mk]
  map_comp {N M K} g g' := by
    ext f x
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (f.1 x)
    change complTrans (g ≫ g').le (f.1 x) = complTrans g'.le (complTrans g.le (f.1 x))
    rw [← hy, complTrans_mk, complTrans_mk, complTrans_mk]

/-- If every finite quotient of `Γ` is a quotient of `Λ`, then the completion of `Λ` maps
continuously onto the completion of `Γ`. -/
theorem compl_exists_surjection {Λ Γ : Type} [Group Λ] [Group Γ] (hΛ : Group.FG Λ)
    (h : ∀ (Q : Type) [Group Q] [Finite Q], IsQuotientOf Q Γ → IsQuotientOf Q Λ) :
    ∃ F : Completion Λ →ₜ* Completion Γ, Function.Surjective F := by
  have hfin : ∀ N, Finite ((complSurjections Λ Γ).obj N) := fun N => by
    have : Finite (Λ →* Γ ⧸ N.toSubgroup) := compl_finite_hom hΛ
    exact inferInstanceAs (Finite {f : Λ →* Γ ⧸ N.toSubgroup // Function.Surjective f})
  have hne : ∀ N, Nonempty ((complSurjections Λ Γ).obj N) := fun N => by
    obtain ⟨f, hf⟩ := h (Γ ⧸ N.toSubgroup) ⟨QuotientGroup.mk' _, QuotientGroup.mk'_surjective _⟩
    exact ⟨⟨f, hf⟩⟩
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_cofiltered_system (complSurjections Λ Γ)
  have hcompat : ∀ {N M : FiniteIndexNormalSubgroup Γ} (g : N ⟶ M) (x : Λ),
      complTrans g.le ((s N).1 x) = (s M).1 x := fun g x =>
    DFunLike.congr_fun (congrArg Subtype.val (hs g)) x
  let φ : Λ →* Completion Γ :=
    { toFun x := ⟨fun N => (s N).1 x, fun _ _ g => hcompat g x⟩
      map_one' := compl_ext fun N => map_one (s N).1
      map_mul' x y := compl_ext fun N => map_mul (s N).1 x y }
  obtain ⟨F, hF⟩ := compl_exists_lift (Completion Γ) φ
  have hd : DenseRange φ := compl_denseRange φ fun N => (s N).2
  refine ⟨F, Set.range_eq_univ.1 ?_⟩
  have hc : IsClosed (Set.range F) := (isCompact_range F.continuous_toFun).isClosed
  rw [← hc.closure_eq]
  refine (hd.mono ?_).closure_eq
  rintro _ ⟨x, rfl⟩
  exact ⟨toCompletion Λ x, hF x⟩

/-- The projection of the completion to a finite discrete quotient is continuous. -/
theorem complProj_continuous {G : Type} [Group G] (N : FiniteIndexNormalSubgroup G) :
    @Continuous _ _ _ ⊥ (complProj N) :=
  (continuous_apply N).comp continuous_subtype_val

/-- A continuous surjective endomorphism of the completion of a finitely generated group is
injective. -/
theorem compl_hopfian {G : Type} [Group G] (hG : Group.FG G)
    (F : Completion G →ₜ* Completion G) (hF : Function.Surjective F) :
    Function.Injective F := by
  intro x y hxy
  refine compl_ext fun N => ?_
  let _ : TopologicalSpace (G ⧸ N.toSubgroup) := ⊥
  have _ : DiscreteTopology (G ⧸ N.toSubgroup) := ⟨rfl⟩
  have _ : Finite (G →* G ⧸ N.toSubgroup) := compl_finite_hom hG
  have _ : Finite (Completion G →ₜ* G ⧸ N.toSubgroup) :=
    Finite.of_injective (fun χ => χ.toMonoidHom.comp (toCompletion G)) fun χ χ' h =>
      compl_hom_ext fun z => DFunLike.congr_fun h z
  have hinj : Function.Injective
      fun χ : Completion G →ₜ* G ⧸ N.toSubgroup => χ.comp F := fun χ χ' h => by
    refine DFunLike.ext _ _ fun z => ?_
    obtain ⟨w, rfl⟩ := hF z
    exact DFunLike.congr_fun h w
  obtain ⟨χ, hχ⟩ := Finite.surjective_of_injective hinj ⟨complProj N, complProj_continuous N⟩
  have key : ∀ z, complProj N z = χ (F z) := fun z => (DFunLike.congr_fun hχ z).symm
  rw [key, key, hxy]

/-- Finitely generated groups with the same finite quotients have isomorphic profinite
completions. -/
theorem compl_forward {Λ Γ : Type} [Group Λ] [Group Γ] (hΛ : Group.FG Λ) (hΓ : Group.FG Γ)
    (h : SameFiniteQuotients Λ Γ) : Nonempty (Completion Λ ≃ₜ* Completion Γ) := by
  obtain ⟨F, hF⟩ := compl_exists_surjection hΛ fun Q _ _ => (h Q).2
  obtain ⟨F', hF'⟩ := compl_exists_surjection hΓ fun Q _ _ => (h Q).1
  have hinj : Function.Injective F :=
    Function.Injective.of_comp (compl_hopfian hΛ (F'.comp F) (hF'.comp hF))
  let e : Completion Λ ≃ₜ Completion Γ :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hinj, hF⟩) F.continuous_toFun
  exact ⟨{ e with map_mul' := map_mul F }⟩

/-- If the profinite completions are isomorphic, then every finite quotient of `Λ` is a quotient of
`Γ`. -/
theorem compl_backward {Λ Γ : Type} [Group Λ] [Group Γ]
    (e : Completion Λ ≃ₜ* Completion Γ) (Q : Type) [Group Q] [Finite Q]
    (h : IsQuotientOf Q Λ) : IsQuotientOf Q Γ := by
  obtain ⟨f, hf⟩ := h
  let _ : TopologicalSpace Q := ⊥
  have _ : DiscreteTopology Q := ⟨rfl⟩
  obtain ⟨F, hF⟩ := compl_exists_lift_finite f
  have hFs : Function.Surjective F := fun q => by
    obtain ⟨x, rfl⟩ := hf q
    exact ⟨toCompletion Λ x, hF x⟩
  refine ⟨(F.toMonoidHom.comp e.symm.toMulEquiv.toMonoidHom).comp (toCompletion Γ), ?_⟩
  have hd : DenseRange ((F ∘ e.symm) ∘ toCompletion Γ) :=
    (hFs.comp e.symm.surjective).denseRange.comp (compl_denseRange_eta Γ)
      (F.continuous_toFun.comp e.symm.continuous)
  exact Set.range_eq_univ.1 (dense_discrete.1 hd)

/-- Two finitely generated groups have the same finite quotients if and only if their profinite
completions are isomorphic as topological groups. -/
theorem sec_1_completion_proof (Λ Γ : Type) [Group Λ] [Group Γ] (hΛ : Group.FG Λ)
    (hΓ : Group.FG Γ) :
    SameFiniteQuotients Λ Γ ↔
      Nonempty (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Λ) ≃ₜ*
        ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Γ)) :=
  ⟨compl_forward hΛ hΓ, fun ⟨e⟩ Q _ _ => ⟨compl_backward e Q, compl_backward e.symm Q⟩⟩

end NECRigidity
