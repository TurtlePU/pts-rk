{-# OPTIONS --cubical --safe --guardedness #-}
module PTSNormalExamples where

open import PTSPrelude
open import PTSNormal
import CombinatoryCheckedTraversalExamples as Input

-- Whole dependent records compute, including inferred types and certificates.
closed-beta : normalize ε Input.input Input.coherent ≡ univ 3
closed-beta = refl
closed-beta-other-history : normalize ε Input.input Input.other-history ≡ univ 3
closed-beta-other-history = refl
inferred-type : tyOf (normalize ε Input.input Input.coherent) ≡ (zero , U zero)
inferred-type = refl

-- Universe coding is definitionally inverse on arbitrary open intrinsic data.
open-coding : {Γ : Con} {r : Nat} (A : Ty Γ r) → El r (codeOf A) ≡ A
open-coding A = refl
open-decoding : {Γ : Con} {r : Nat} (t : TmAt Γ (U r)) → codeOf (El r t) ≡ t
open-decoding t = refl

-- The public intrinsic constructors also compute without an annotated-input
-- coherence witness. This polymorphic identity has two dependent binders.
private
  Γ₁ = ext ε (U zero)
  X : Ty Γ₁ zero
  X = El zero (q {Γ = ε} (U zero))
  family : Ty Γ₁ 1
  family = Pi X (subTy X (p X))
  polymorphic-id : TmAt ε (Pi (U zero) family)
  polymorphic-id = lam (U zero) (lam X (q X))
  at-universe : TmAt ε (Pi (U zero) (U zero))
  at-universe = app (U zero) family polymorphic-id (codeOf (U zero))

polymorphic-beta : apply (U zero) (U zero) at-universe (codeOf (U 3)) ≡ univ 3
polymorphic-beta = refl
polymorphic-type-code : El zero (app (U zero) (U zero) at-universe (codeOf (U 3))) ≡ U 3
polymorphic-type-code = refl
