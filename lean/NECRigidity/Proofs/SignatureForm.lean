-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NECRigidity.Defs.Basic
public import NECRigidity.Defs.Signature

/-!
# An intermediate form of Theorem A for signatures
-/

@[expose] public section

namespace NECRigidity

/-- Parts (1) and (2) of Theorem A, in terms of signatures. Let `σ` be a proper signature with
`χ(σ) < 0`, and let `Λ` be a finitely generated, residually finite group with the same finite
quotients as `NECGroup σ`. Then `Λ` is isomorphic to `NECGroup σ'` for a proper signature `σ'` whose
orientation-preserving subgroup has the same Fuchsian signature as that of `σ`.

An intermediate statement: it is proved from the four inputs in `thmA_signature_form`. -/
def TheoremASignatureForm : Prop :=
  ∀ σ : NECSignature, σ.IsProper → σ.chi < 0 →
    ∀ (Λ : Type) [Group Λ], Group.FG Λ → Group.ResiduallyFinite Λ →
      SameFiniteQuotients Λ (NECGroup σ) →
        ∃ σ' : NECSignature, σ'.IsProper ∧ Nonempty (Λ ≃* NECGroup σ') ∧ σ'.fuchsian = σ.fuchsian

end NECRigidity
