{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryLiteralPatterns where

-- Pure algebraic image syntax for the strong QIIRT. No native syntax,
-- interpretation, normalization, or typing proof is imported here.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CombinatoryAnnotatedCode as A
private module T = A.Syntax A.CatalogueAtom
private variable m n : Nat

data Code (n : Nat) : Set where
  universe : Nat → Code n
  atom : A.CatalogueAtom → Code n
  var : Fin n → Code n
  _·_ : Code n → Code n → Code n
infixl 20 _·_

rename : (Fin m → Fin n) → Code m → Code n
rename ρ (universe i) = universe i
rename ρ (atom h) = atom h
rename ρ (var i) = var (ρ i)
rename ρ (f · x) = rename ρ f · rename ρ x

erase : T.Code n → Code n
erase (T.universe i) = universe i
erase (T.atom h) = atom h
erase (T.var i) = var i
erase (T.application a b D E f x) = erase f · erase x

data Image (D : Code n) : Code n → Code (suc n) → Set where
  identity : (a : Nat) → Image D (atom (A.I1 a) · D) (var fzero)
  constant : (r a : Nat) (T t : Code n)
    → Image D (atom (A.base (A.K r a)) · T · D · t) (rename fsuc t)
  application : (a b c : Nat) (B C : Code n) {f g : Code n} {u v : Code (suc n)}
    → Image D f u → Image D g v
    → Image D (atom (A.base (A.S a b c)) · D · B · C · f · g) (u · v)
