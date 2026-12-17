-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Group.End
public import Mathlib.GroupTheory.Index
public import NECRigidity.Defs.Basic
public import NECRigidity.Defs.Surface

/-!
# The four inputs of Theorems A and B

These four propositions are NOT proved here. They are used only as explicit hypotheses of the theorems
that need them, and nothing is assumed globally.

* `SurfaceGroupsRigid`: Corollary 7.1 of the paper.
* `SurfaceSubgroupInput`: Selberg's lemma together with Lemma 8.1 of the paper.
* `RealizationInput`: Nielsen realization, with Macbeath's presentations.
* `FuchsianInput`: the theorem of Bridson, Conder and Reid, with the signatures of Fuchsian groups.
-/

@[expose] public section

namespace NECRigidity

/-- Corollary 7.1, a result of the paper that is NOT proved here: the fundamental groups of closed
orientable surfaces of genus at least `2` are profinitely rigid in the absolute sense. -/
def SurfaceGroupsRigid : Prop :=
  ∀ g : ℕ, 2 ≤ g → AbsolutelyProfinitelyRigid (SurfaceGroup g)

/-- NOT proved here: Selberg's lemma, together with Lemma 8.1, a result of the paper. A proper
cocompact hyperbolic NEC group has a normal subgroup `S` of finite index, isomorphic to `π_1(Σ_g)` with
`g ≥ 2`, such that every element that acts trivially on `H¹(S; ℤ/3)` lies in `S`, and such that
conjugation by `x` reverses the orientation of `S` if and only if the orientation character is `-1` at
`x`. -/
def SurfaceSubgroupInput : Prop :=
  ∀ σ : NECSignature, σ.IsProper → σ.chi < 0 →
    ∃ (g : ℕ) (S : Subgroup (NECGroup σ)) (_ : S.Normal) (e : S ≃* SurfaceGroup g),
      2 ≤ g ∧ S.FiniteIndex ∧
      (∀ x : NECGroup σ, (∀ u : S →* Multiplicative (ZMod 3),
        u.comp (MulAut.conjNormal x).toMonoidHom = u) → x ∈ S) ∧
      ∀ x : NECGroup σ, σ.sign x = -1 ↔
        ReversesOrientation ((e.symm.trans (MulAut.conjNormal x)).trans e)

/-- NOT proved here: Nielsen realization [Ker83, Theorem 5], with the theorem of Dehn, Nielsen and Baer
[FM12, Theorem 8.1] and the presentations of Macbeath [Mac67]. A finite group `Q` that acts faithfully
on `π_1(Σ_g)`, `g ≥ 2`, by outer automorphisms, not all of them orientation-preserving, comes from a
proper cocompact hyperbolic NEC group that contains `π_1(Σ_g)` as a normal subgroup with quotient `Q`.
The outer action is given by automorphisms `A q` that are multiplicative up to inner automorphisms. -/
def RealizationInput : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ (Q : Type) [Group Q] [Finite Q] (A : Q → MulAut (SurfaceGroup g)),
    (∀ q r : Q, ∃ s : SurfaceGroup g, ∀ x, A q (A r x) = s * A (q * r) x * s⁻¹) →
    (∀ q : Q, (∃ s : SurfaceGroup g, ∀ x, A q x = s * x * s⁻¹) → q = 1) →
    (∃ q : Q, ReversesOrientation (A q)) →
    ∃ (σ : NECSignature) (i : SurfaceGroup g →* NECGroup σ) (p : NECGroup σ →* Q),
      σ.IsProper ∧ σ.chi < 0 ∧ Function.Injective i ∧ Function.Surjective p ∧ i.range = p.ker ∧
      (∀ y : NECGroup σ, ∃ s : SurfaceGroup g, ∀ x, y * i x * y⁻¹ = i (s * A (p y) x * s⁻¹)) ∧
      ∀ y : NECGroup σ, σ.sign y = -1 ↔ ReversesOrientation (A (p y))

/-- NOT proved here: [BCR16, Theorem 1.1], with the signature of the orientation-preserving subgroup
(Lemma 8.4, [Sin74, Theorem 2]) and the classification of cocompact Fuchsian groups. If the
orientation-preserving subgroups of two proper cocompact hyperbolic NEC groups have the same finite
quotients, then they are isomorphic, and they have the same Fuchsian signature. -/
def FuchsianInput : Prop :=
  ∀ σ σ' : NECSignature, σ.IsProper → σ.chi < 0 → σ'.IsProper → σ'.chi < 0 →
    SameFiniteQuotients σ'.sign.ker σ.sign.ker →
      Nonempty (σ'.sign.ker ≃* σ.sign.ker) ∧ σ'.fuchsian = σ.fuchsian

end NECRigidity
