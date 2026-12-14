{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryForwardHilbert where

-- Transfer the actual original forward compiler to a specified literal
-- Hilbert vocabulary by independently certified atomic replacement programs.
-- Finite literal61/66 instances remain a distinct construction obligation.
open import PTSPrelude
import Cubical.HITs.PropositionalTruncation as PT
open PT using (∣_∣₁)
import NativeTyping as N
import BoundedReduction as Raw
import AnnotatedCombinatorySource as Annotated
import CombinatoryAnnotatedCode as Code
import CombinatoryNativeAnnotations as Ann
import CombinatoryStrongDeduction as Source
import CombinatoryNativeAtomTyping as Atoms
import CombinatoryOriginalForwardTyping as Compiler
import NativeApplicativeHilbert as Hilbert
private module S = Annotated.CatalogueSource

catalogue : Hilbert.Vocabulary
catalogue = record
  { Label = Code.CatalogueAtom
  ; subject = λ h → Ann.expand (S.atom h)
  ; classifier = λ h → Atoms.expand (Source.classifier h)
  ; atom-typed = Atoms.atom-typed N.empty
  }
module SourceTheory = Hilbert.Theory catalogue

erase : S.Code zero → SourceTheory.Code
erase (S.universe i) = SourceTheory.universe i
erase (S.atom h) = SourceTheory.atom h
erase (S.var ())
erase (S.application a b D E f x) = SourceTheory.apply (erase f) (erase x)

expand-erase : (t : S.Code zero) → SourceTheory.expand (erase t) ≡ Ann.expand t
expand-erase (S.universe i) = refl
expand-erase (S.atom h) = refl
expand-erase (S.var ())
expand-erase (S.application a b D E f x) = cong₂ Raw.app (expand-erase f) (expand-erase x)

module Into (target : Hilbert.Vocabulary)
  (atoms : Hilbert.Replacement.Atomic catalogue target) where
  module Target = Hilbert.Theory target
  private module Map = Hilbert.Replacement.Apply catalogue target atoms

  translate : S.Code zero → Target.Code
  translate t = Map.translate (erase t)

  forward : (t : S.Code zero) → Raw.Steps (Target.expand (translate t)) (Ann.expand t)
  forward t = subst (Raw.Steps _) (expand-erase t) (Map.forward-code (erase t))

  typing : (t : S.Code zero) {A : N.Term zero}
    → N.Typ N.empty (Ann.expand t) A → N.Typ N.empty (Target.expand (translate t)) A
  typing t {A} h = Map.typing (erase t)
    (subst (λ t → N.Typ N.empty t A) (sym (expand-erase t)) h)

  derivation : ∀ {t A} → Compiler.Judgment t A → Target.Derivation t A
  derivation j = Target.forward-programs (translate (Compiler.Program.code subject))
    (translate (Compiler.Program.code classifier))
    (typing (Compiler.Program.code subject) (Compiler.Program.typed subject))
    (typing (Compiler.Program.code classifier) (Compiler.Program.typed classifier))
    (Raw.steps-trans (forward (Compiler.Program.code subject)) (Compiler.Program.forward subject))
    (Raw.steps-trans (forward (Compiler.Program.code classifier)) (Compiler.Program.forward classifier))
    where
    subject = Compiler.Judgment.subject j
    classifier = Compiler.Judgment.classifier j

  complete : ∀ {t A} → N.Typ N.empty t A → Target.Derives t A
  complete h = PT.map derivation (Compiler.judgment h)
