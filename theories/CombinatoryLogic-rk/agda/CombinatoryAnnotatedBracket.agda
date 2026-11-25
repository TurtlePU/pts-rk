{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryAnnotatedBracket where

-- Structural bracket compilation WITH reconstructed output annotations.
-- Source typing is proved separately; this computational program has no
-- native/QIIRT/proof argument and recurses only on the original source tree.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Unit using (Unit)
import CatalogueBasis as B
import CombinatoryAnnotatedCode as A
import CombinatoryPrefixReannotation as P
private module T = A.Syntax A.CatalogueAtom

private
  variable n : Nat

  Cases : Set → Nat → Set
  Cases X zero = Unit
  Cases X (suc n) = X → (Fin n → X) → X

  cases : ∀ {X n} → Fin n → Cases X n
  cases fzero z s = z
  cases (fsuc i) z s = s i

Classifiers : Set
Classifiers = A.CatalogueAtom → T.Code zero

Context : Nat → Set
Context n = Fin n → Σ Nat (λ _ → T.Code n)

constant : (a b : Nat) → T.Code n → T.Code n → T.Code n → T.Code n
constant a b D E t = P.annotated (P.original (B.K a b))
  (P.snoc (P.snoc (P.snoc P.empty D) E) t)

identity : (a : Nat) → T.Code n → T.Code n
identity a D = P.annotated (P.original (B.I1 a)) (P.snoc P.empty D)

application : (a b c : Nat) → T.Code n → T.Code n → T.Code n → T.Code n → T.Code n → T.Code n
application a b c D E F f x = P.annotated (P.original (B.S a b c))
  (P.snoc (P.snoc (P.snoc (P.snoc (P.snoc P.empty D) E) F) f) x)

compile : Classifiers → Context n → Nat → T.Code n → T.Code (suc n) → T.Code n
compile cls Γ a D (T.universe i) = constant zero a (T.universe zero) D (T.universe i)
compile cls Γ a D (T.atom h) = constant (A.catalogue-rank h) a
  (T.rename (λ ()) (cls h)) D (T.atom h)
compile cls Γ a D (T.var i) = cases i (identity a D)
  (λ j → constant (fst (Γ j)) a (snd (Γ j)) D (T.var j))
compile cls Γ a D (T.application b c E F f x) = application a b c D
  (compile cls Γ a D E) (compile cls Γ a D F) (compile cls Γ a D f) (compile cls Γ a D x)

compile-fixed : Context n → Nat → T.Code n → T.Code (suc n) → T.Code n
compile-fixed = compile A.classifier-program
