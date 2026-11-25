{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalContextData where

-- Shared pure context syntax: no native terms or typing judgments occur.
open import PTSPrelude
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalAtoms as Atom
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

data Telescope : Nat → Set where
  empty : Telescope zero
  extend : Telescope n → Nat → T.Code n → Telescope (suc n)

declarations : Telescope n → C.Context n
declarations empty ()
declarations (extend Γ r D) = Atom.extend (declarations Γ) r D

budget : Telescope n → Nat
budget empty = zero
budget (extend Γ r D) = max r (budget Γ)
