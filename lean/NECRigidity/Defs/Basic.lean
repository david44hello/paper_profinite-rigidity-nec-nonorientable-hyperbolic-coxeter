-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.ResiduallyFinite

/-!
# Finite quotients and absolute profinite rigidity

* `IsQuotientOf Q G`: some homomorphism `G →* Q` is surjective.
* `SameFiniteQuotients Λ Γ`: `C(Λ) = C(Γ)`, the two groups have the same finite quotients up to
  isomorphism.
* `AbsolutelyProfinitelyRigid Γ`: every finitely generated, residually finite group `Λ` with
  `C(Λ) = C(Γ)` is isomorphic to `Γ`.
* `HasFiniteAbsoluteGenus Γ`: up to isomorphism, only finitely many finitely generated, residually
  finite groups have the same finite quotients as `Γ`.
-/

@[expose] public section

namespace NECRigidity

/-- `Q` is a quotient of `G`: some homomorphism `G →* Q` is surjective. -/
def IsQuotientOf (Q G : Type) [Group Q] [Group G] : Prop :=
  ∃ f : G →* Q, Function.Surjective f

/-- `C(Λ) = C(Γ)`: a finite group is a quotient of `Λ` if and only if it is a quotient of `Γ`. -/
def SameFiniteQuotients (Λ Γ : Type) [Group Λ] [Group Γ] : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q], IsQuotientOf Q Λ ↔ IsQuotientOf Q Γ

/-- Absolute profinite rigidity (Section 1): every finitely generated, residually finite group
`Λ` with `C(Λ) = C(Γ)` is isomorphic to `Γ`. -/
def AbsolutelyProfinitelyRigid (Γ : Type) [Group Γ] : Prop :=
  ∀ (Λ : Type) [Group Λ], Group.FG Λ → Group.ResiduallyFinite Λ →
    SameFiniteQuotients Λ Γ → Nonempty (Λ ≃* Γ)

/-- The absolute profinite genus of `Γ` is finite: there is a finite list of groups such that every
finitely generated, residually finite group `Λ` with `C(Λ) = C(Γ)` is isomorphic to one of them. -/
def HasFiniteAbsoluteGenus (Γ : Type) [Group Γ] : Prop :=
  ∃ (n : ℕ) (F : Fin n → GrpCat.{0}), ∀ (Λ : Type) [Group Λ], Group.FG Λ →
    Group.ResiduallyFinite Λ → SameFiniteQuotients Λ Γ → ∃ i, Nonempty (Λ ≃* F i)

end NECRigidity
