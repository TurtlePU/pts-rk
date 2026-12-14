{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCheckedTraversal where

-- The public result is indexed by execute's exact pure data. Its irrelevant
-- certificate is derived from the independent original annotation guards.
open import PTSPrelude
open import CombinatoryCheckedNormal
import CombinatoryAnnotatedCode as A
import CombinatoryNormalDeclarations as D
import CombinatoryNativeAnnotations as Ann
import CombinatoryNormalTraversal as Run
import CombinatoryNormalTraversalProperties as Properties
import CombinatoryNormalInferredEvidence as Evidence
import CombinatoryCheckedValues as Values
import CombinatoryCheckedVariables as Variables
import NativeTyping as Native
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

declarations : (Γ : Con n) → D.Declarations (native Γ) (scope Γ)
declarations Γ = record { evidence = Variables.declaration-evidence Γ ; typed = Variables.declaration-typed Γ }

normalize : (Γ : Con n) (t : T.Code n) → Ann.Coherent (native Γ) t → Values.Value Γ
normalize Γ t c = Values.make Γ (Run.execute (scope Γ) t)
  (Evidence.from-result (Run.complete (wellformed Γ) (declarations Γ) c))

computes : (Γ : Con n) (t : T.Code n) (c : Ann.Coherent (native Γ) t)
  → Values.inferred (normalize Γ t c) ≡ Run.execute (scope Γ) t
computes Γ t c = refl

history : (Γ : Con n) (t : T.Code n) (c c′ : Ann.Coherent (native Γ) t)
  → normalize Γ t c ≡ normalize Γ t c′
history Γ t c c′ = refl

beta-complete : (Γ : Con n) (t u : T.Code n)
  (ct : Ann.Coherent (native Γ) t) (cu : Ann.Coherent (native Γ) u)
  → Native.Beta (Ann.expand t) (Ann.expand u) → normalize Γ t ct ≡ normalize Γ u cu
beta-complete Γ t u ct cu eq = Values.congruence Γ
  (Properties.beta-complete (wellformed Γ) (declarations Γ) ct cu eq)
  (Evidence.from-result (Run.complete (wellformed Γ) (declarations Γ) ct))
  (Evidence.from-result (Run.complete (wellformed Γ) (declarations Γ) cu))
