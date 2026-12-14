{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryLiteralEqualityNormalization where

-- The EXISTING direct traversal constructs this finite source derivation.
-- Its ordinary original typing/coherence hypotheses are unchanged.
open import PTSPrelude
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryLiteralPatterns as P
import CombinatoryLiteralEquality as E
import CombinatoryLiteralEqualityReflection as Reflection
import CombinatoryNativeAnnotations as Ann
import CombinatoryNormalDeclarations as Declarations
import CombinatoryNormalTraversalProperties as Traversal
import NativeTyping as Native
private module T = A.Syntax A.CatalogueAtom

complete : ∀ {n} {Γ : Native.Context n} {Δ : C.Context n} {t u : T.Code n}
  → Native.WellFormed Γ → Declarations.Declarations Γ Δ
  → Ann.Coherent Γ t → Ann.Coherent Γ u → Native.Beta (Ann.expand t) (Ann.expand u)
  → E._≈_ (P.erase t) (P.erase u)
complete wf ds ct cu eq = Reflection.annotated (Traversal.reflection wf ds ct cu eq)
