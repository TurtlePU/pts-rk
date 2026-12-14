{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryStrongDeduction where

-- Independent source deduction on the actual annotated, binder-free grammar.
-- No native syntax, typing, conversion, checker, or normalizer is a rule premise.
-- The eventual intrinsic quotient/computed classifier is a separate construction.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueBasis as Basis
import CatalogueStages as Stages
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as Bracket
import CombinatoryPrefixReannotation as Prefix
import CombinatoryRawBracket as Raw
import CombinatorySourceEquality as Equality
open A.Syntax A.CatalogueAtom public
private variable n : Nat

product-code : (a b : Nat) → Code n → Code n → Code n
product-code a b D E = Prefix.annotated (Prefix.original (Basis.P a b))
  (Prefix.snoc (Prefix.snoc Prefix.empty D) E)

sort-family : (a b : Nat) → Code n → Code n
sort-family a b D = Bracket.constant zero a (universe zero) D (universe b)

family-type : (a b : Nat) → Code n → Code n
family-type a b D = product-code a zero D (sort-family a b D)

family-application : (a b : Nat) → Code n → Code n → Code n → Code n
family-application a b D E x = application a zero D (sort-family a b D) E x

classifier : A.CatalogueAtom → Code n
classifier h = rename (λ ()) (A.classifier-program h)

data Context : Nat → Set where
  empty : Context zero
  extend : Context n → Code n → Context (suc n)

lookup : Context n → Fin n → Code n
lookup empty ()
lookup (extend Γ D) i = Stages.fin-cases (λ _ → Code _) i
  (rename fsuc D) (λ j → rename fsuc (lookup Γ j))

data Typ (Γ : Context n) : Code n → Code n → Set where
  universe-rule : (i : Nat) → Typ Γ (universe i) (universe zero)
  atom-rule : (h : A.CatalogueAtom) → Typ Γ (atom h) (classifier h)
  variable-rule : (i : Fin n) → Typ Γ (var i) (lookup Γ i)
  application-rule : ∀ {a b D E f x}
    → Typ Γ D (universe a)
    → Typ Γ E (family-type a b D)
    → Typ Γ f (product-code a b D E)
    → Typ Γ x D
    → Typ Γ (application a b D E f x) (family-application a b D E x)
  conversion-rule : ∀ {t D E r}
    → Typ Γ t D → Typ Γ E (universe r)
    → Equality._≈_ (Raw.erase D) (Raw.erase E) → Typ Γ t E

data WellFormed : Context n → Set where
  wf-empty : WellFormed empty
  wf-extend : ∀ {Γ : Context n} {D r}
    → WellFormed Γ → Typ Γ D (universe r) → WellFormed (extend Γ D)
