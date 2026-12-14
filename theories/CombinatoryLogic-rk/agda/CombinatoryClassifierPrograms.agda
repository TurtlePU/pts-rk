{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryClassifierPrograms where
open import PTSPrelude
import CatalogueBasis as B
import CatalogueStages as Stages
import CombinatoryAnnotatedCode as A
import DependentBracketImages as I
open import CombinatoryRawBracket
private module T = A.Syntax A.CatalogueAtom

programs : ClassifierPrograms
programs = A.classifier-program

compile-fixed : ∀ {n} → Context n → Nat → I.Code n → T.Code (suc n) → I.Code n
compile-fixed = compile programs

reabstract-fixed : ∀ {n} → (Γ : Context n) (a : Nat) (D : I.Code n)
  (t : T.Code (suc n)) → Σ (I.Code n) (λ f → I.Image D f (erase t))
reabstract-fixed = reabstract programs
