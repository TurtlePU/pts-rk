{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryAnnotatedOpeningLaws where

-- The all-child bracket parser is a literal inverse of the pure compiler.
-- This data-only theorem needs no native syntax, typing or reduction.
open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
open import Cubical.Data.Maybe using (just)
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryAnnotatedOpening as O
import CatalogueStages as St
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

constant-opens : (a b : Nat) (D E t : T.Code n)
  → O.unbracket (C.constant a b D E t) ≡ just (T.rename fsuc t)
constant-opens a b D E t = refl

identity-opens : (a : Nat) (D : T.Code n)
  → O.unbracket (C.identity a D) ≡ just (T.var fzero)
identity-opens a D = refl

application-opens : (a b c : Nat) (D E F f x : T.Code n)
  → O.unbracket (C.application a b c D E F f x)
    ≡ O.assemble b c (O.unbracket E) (O.unbracket F) (O.unbracket f) (O.unbracket x)
application-opens a b c D E F f x = refl

compile-opens : (cls : C.Classifiers) (Γ : C.Context n) (a : Nat)
  (D : T.Code n) (t : T.Code (suc n))
  → O.unbracket (C.compile cls Γ a D t) ≡ just t
compile-opens cls Γ a D (T.universe i) = constant-opens zero a (T.universe zero) D (T.universe i)
compile-opens cls Γ a D (T.atom h) =
  constant-opens (A.catalogue-rank h) a (T.rename (λ ()) (cls h)) D (T.atom h)
compile-opens cls Γ a D (T.var i) = St.fin-cases
  (λ i → O.unbracket (C.compile cls Γ a D (T.var i)) ≡ just (T.var i)) i
  (identity-opens a D)
  (λ j → constant-opens (fst (Γ j)) a (snd (Γ j)) D (T.var j))
compile-opens cls Γ a D (T.application b c E F f x) =
  application-opens a b c D (C.compile cls Γ a D E) (C.compile cls Γ a D F)
    (C.compile cls Γ a D f) (C.compile cls Γ a D x)
  ∙ λ i → O.assemble b c (compile-opens cls Γ a D E i) (compile-opens cls Γ a D F i)
      (compile-opens cls Γ a D f i) (compile-opens cls Γ a D x i)

open-compile : (cls : C.Classifiers) (Γ : C.Context n) (a : Nat)
  (D : T.Code n) (t : T.Code (suc n)) → O.open-code (C.compile cls Γ a D t) ≡ t
open-compile cls Γ a D t = cong O.extract (compile-opens cls Γ a D t)

