{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryAnnotationCoherence where

-- Ordinary proof-side conditions on the redundant source annotations. This
-- is not a typing judgment or a checker: the normalization theorem still
-- requires the ORIGINAL Native.Typ of the expanded program. The extra data
-- only provide original typing of discarded metadata and ensure that an
-- application's numeric domain label is its argument's actual type rank.
-- Derivation from CatalogueSource.Realizes is a separate obligation.
open import PTSPrelude
import CombinatoryAnnotatedCode as A
import CombinatoryRawBracket as R
import DependentBracketImages as I
import NativeTyping as Native
import BoundedReduction as Raw
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

expand : T.Code n → Native.Term n
expand t = I.expand (R.erase t)

data Coherent (Γ : Native.Context n) : T.Code n → Set where
  universe : (i : Nat) → Coherent Γ (T.universe i)
  atom : (h : A.CatalogueAtom) → Coherent Γ (T.atom h)
  free : (i : Raw.Fin n) → Coherent Γ (T.var i)
  application : {a b : Nat} {D E f x : T.Code n}
    → Coherent Γ D → Coherent Γ E → Coherent Γ f → Coherent Γ x
    → Native.Typ Γ (expand D) (Raw.U a)
    → (V : Native.Term n) → Native.Typ Γ (expand E) V
    → Native.Typ Γ (expand x) (expand D)
    → Coherent Γ (T.application a b D E f x)
