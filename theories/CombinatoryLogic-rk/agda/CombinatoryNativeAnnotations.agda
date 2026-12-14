{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNativeAnnotations where

-- Complete ORIGINAL native guards for the enriched source syntax. These
-- are proof-side annotation facts, not replacement typing/checker rules.
-- The family is applied to the genuine fresh native variable, retaining
-- every original lambda annotation in the raw expansion.
open import PTSPrelude
open import FiniteSyntax using (fzero)
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotationCoherence as Old
import NativeTyping as Native
import BoundedReduction as Raw
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

expand : T.Code n → Native.Term n
expand = Old.expand

opened : T.Code n → Native.Term (suc n)
opened E = Raw.app (Raw.shift (expand E)) (Raw.var fzero)

data Coherent (Γ : Native.Context n) : T.Code n → Set where
  universe : (i : Nat) → Coherent Γ (T.universe i)
  atom : (h : A.CatalogueAtom) → Coherent Γ (T.atom h)
  free : (i : Raw.Fin n) → Coherent Γ (T.var i)
  application : {a b : Nat} {D E f x : T.Code n}
    → Coherent Γ D → Coherent Γ E → Coherent Γ f → Coherent Γ x
    → Native.Typ Γ (expand D) (Raw.U a)
    → Native.Typ Γ (expand E) (Raw.pi (expand D) (Raw.U b))
    → Native.Typ Γ (expand f) (Raw.pi (expand D) (opened E))
    → Native.Typ Γ (expand x) (expand D)
    → Coherent Γ (T.application a b D E f x)

rank-coherent : {Γ : Native.Context n} {t : T.Code n} → Coherent Γ t → Old.Coherent Γ t
rank-coherent (universe i) = Old.universe i
rank-coherent (atom h) = Old.atom h
rank-coherent (free i) = Old.free i
rank-coherent (application {b = b} {D = D} cD cE cf cx hD hE hf hx) =
  Old.application (rank-coherent cD) (rank-coherent cE) (rank-coherent cf) (rank-coherent cx)
    hD (Raw.pi (expand D) (Raw.U b)) hE hx
