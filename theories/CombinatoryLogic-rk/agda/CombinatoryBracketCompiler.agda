{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryBracketCompiler where

-- Compatibility with source certificates is a view into data-only runtime.
open import PTSPrelude
import AnnotatedCombinatorySource as A
import CombinatoryRawBracket as Raw
import DependentBracketImages as I
import BoundedReduction as R
open A.CatalogueSource using (Code; Context; declaration)
open Raw public using (ClassifierPrograms; atom-code; erase)
open import CombinatoryClassifierCertificate public
private variable n : Nat

compile : ClassifierPrograms → (Γ : Context n) (a : Nat) (A : I.Code n)
  → Code (suc n) → I.Code n
compile cls Γ a A t = Raw.compile cls (declaration Γ) a A t

compiles-to-image : (cls : ClassifierPrograms) (Γ : Context n) (a : Nat)
  (A : I.Code n) (t : Code (suc n)) → I.Image A (compile cls Γ a A t) (erase t)
compiles-to-image cls Γ a A t = Raw.compiles-to-image cls (declaration Γ) a A t

reabstract : (cls : ClassifierPrograms) (Γ : Context n) (a : Nat)
  (A : I.Code n) (t : Code (suc n)) → Σ (I.Code n) (λ f → I.Image A f (erase t))
reabstract cls Γ a A t = Raw.reabstract cls (declaration Γ) a A t

compile-sound : (cls : ClassifierPrograms) (Γ : Context n) (a : Nat)
  (A : I.Code n) (t : Code (suc n))
  → R.Steps (I.expand (compile cls Γ a A t)) (R.lam (I.expand A) (I.expand (erase t)))
compile-sound cls Γ a A t = Raw.compile-sound cls (declaration Γ) a A t

