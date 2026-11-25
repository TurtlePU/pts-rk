{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCheckedEvaluationAgreement where

-- The direct binder-free algorithm and the original-source adequacy map
-- agree as whole public values. Neither algorithm is defined through the other.
open import PTSPrelude
open import CombinatoryCheckedNormal
import CombinatoryAnnotatedCode as A
import CombinatoryNativeAnnotations as Ann
import CombinatoryCheckedTraversal as Direct
import CombinatoryNormalTraversal as Run
import CombinatoryNormalInferredEvidence as E
import CombinatoryCheckedValues as Values
import CombinatoryCheckedNativeQuotation as Public
import CombinatoryCheckedNativeRetraction as Original
import CombinatoryNativeQuotation as Q
import NativeTyping as Native
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

agreement : (Γ : Con n) (t : T.Code n) (c : Ann.Coherent (native Γ) t)
  {A : Native.Term n} (h : Native.Typ (native Γ) (Ann.expand t) A)
  → Direct.normalize Γ t c ≡ Original.normalize Γ (Ann.expand t) h
agreement Γ t c h = Values.congruence Γ (sym (Run.Result.computes rt))
  (E.from-result rt) (E.from-value (Run.Result.value rt))
  ∙ Public.complete Γ q (Q.reify (Ann.expand t) (wellformed Γ) (Direct.declarations Γ) h) Native.beta-refl
  where
  rt = Run.complete (wellformed Γ) (Direct.declarations Γ) c
  q = Q.quoted (Run.Result.value rt) (Run.Result.forward rt)
