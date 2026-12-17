-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

/-!
# The profinite completion

* `Completion G`: Mathlib's profinite completion `Ĝ`, the limit of the finite quotients of `G`.
* `toCompletion G`: the canonical homomorphism `G → Ĝ`.
-/

@[expose] public section

namespace NECRigidity

/-- The profinite completion of a group. -/
abbrev Completion (G : Type) [Group G] : ProfiniteGrp.{0} :=
  ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)

/-- The canonical homomorphism from a group to its profinite completion. -/
def toCompletion (G : Type) [Group G] : G →* Completion G :=
  (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom

end NECRigidity
