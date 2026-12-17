-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NECRigidity.Defs.Signature

/-!
# Finite generation of the presented groups

All groups that occur are presented on finitely many generators, so they are finitely generated.
-/

@[expose] public section

namespace NECRigidity

/-- A presented group on finitely many generators is finitely generated. -/
theorem pres_fg_presentedGroup {α : Type} [Finite α] (rels : Set (FreeGroup α)) :
    Group.FG (PresentedGroup rels) :=
  Group.fg_of_surjective (PresentedGroup.mk_surjective rels)

/-- Macbeath's presentation has finitely many generators. -/
theorem pres_finite_necGen (σ : NECSignature) : Finite (NECGen σ) := by
  let f : NECGen σ → (Fin σ.cone.length ⊕ Fin σ.cycles.length) ⊕
      (Σ j : Fin σ.cycles.length, Fin ((σ.cycles.get j).length + 1)) ⊕ Fin 3 × Fin σ.genus
    | .x i => .inl (.inl i)
    | .e j => .inl (.inr j)
    | .c j l => .inr (.inl ⟨j, l⟩)
    | .a _ i => .inr (.inr (0, i))
    | .b _ i => .inr (.inr (1, i))
    | .d _ i => .inr (.inr (2, i))
  refine Finite.of_injective f ?_
  intro u v huv
  cases u <;> cases v <;> simp_all [f]

/-- `NECGroup σ` is finitely generated. -/
theorem necGroup_fg_proof (σ : NECSignature) : Group.FG (NECGroup σ) :=
  haveI := pres_finite_necGen σ
  pres_fg_presentedGroup _

/-- `π_1(N_k)` is finitely generated. -/
theorem nonorientableSurfaceGroup_fg_proof (k : ℕ) : Group.FG (NonorientableSurfaceGroup k) :=
  pres_fg_presentedGroup _

/-- `Δ*(p, q, r)` is finitely generated. -/
theorem triangleReflectionGroup_fg_proof (p q r : ℕ) :
    Group.FG (TriangleReflectionGroup p q r) :=
  pres_fg_presentedGroup _

/-- The right-angled `m`-gon group is finitely generated. -/
theorem rightAngledPolygonGroup_fg_proof (m : ℕ) (hm : 0 < m) :
    Group.FG (RightAngledPolygonGroup m) :=
  haveI : NeZero m := ⟨hm.ne'⟩
  pres_fg_presentedGroup _

end NECRigidity
