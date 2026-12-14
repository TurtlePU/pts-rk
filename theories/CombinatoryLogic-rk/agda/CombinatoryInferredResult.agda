{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryInferredResult where

-- Proof-free inferred data. Application reconstructs its domain and family
-- annotations from the head's represented product type, rather than accepting
-- the caller's previous annotation trees. The hereditary operations below
-- are the concrete rank-recursive evaluator, not supplied normalization maps.
-- Recursive canonicity of every resulting annotation remains separate.
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import Cubical.Data.Maybe using (Maybe; just; nothing)
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalAtoms as Atom
import CombinatoryAnnotatedOpening as Opening
import CombinatoryPrefixReannotation as P
import CombinatoryHereditary as H
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

record Inferred (n : Nat) : Set where
  constructor inferred
  field
    term type : T.Code n
    rank : Nat
open Inferred

universe : Nat → Inferred n
universe i = inferred (T.universe i) (T.universe zero) zero

free : C.Context n → Fin n → Inferred n
free Γ i = inferred (T.var i) (snd (Γ i)) (fst (Γ i))

function : C.Context n → (a : Nat) → T.Code n → Inferred (suc n) → Inferred n
function Γ a D body = inferred (C.compile-fixed Γ a D (term body))
  (Atom.product Γ a (rank body) D (type body)) (max (suc a) (rank body))

product : C.Context n → (a b : Nat) → T.Code n → T.Code (suc n) → Inferred n
product Γ a b D body = inferred (Atom.product Γ a b D body)
  (T.universe (max (suc a) b)) zero

apply-view : C.Context n → Inferred n → Inferred n → H.Product n → Maybe (Inferred n)
apply-view Γ f x (H.product a b D body) = P.choose
  (H.apply (H.hereditary a) Γ a b D (C.compile-fixed Γ a D body) (term f) (term x))
  (λ t′ → P.choose (H.hereditary a Γ (Opening.single (term x)) body)
    (λ T′ → just (inferred t′ T′ b)))

application : C.Context n → Inferred n → Inferred n → Maybe (Inferred n)
application Γ f x = P.choose (H.product-view (type f)) (apply-view Γ f x)
