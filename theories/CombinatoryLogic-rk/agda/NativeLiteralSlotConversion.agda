{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralSlotConversion where

-- Classifier slots may be beta-convertible to native templates. This lemma
-- transports original typing only; runtime forward reduction is separate.
open import PTSPrelude
open import FiniteSyntax using (Fin)
import NativeLiteralPrograms as P
import NativeLiteralProgramSubstitution as Action
import NativeTyping as N
import NativeInversion as Inversion
import NativePreservation as Preservation
import NativeAlgebra as Algebra
import BoundedReduction as R

module ApplyBeta {k : Nat} (ρ : Fin k → N.Term zero) (θ : Fin k → P.Code zero)
  (typed : (i : Fin k) → P.Typed N.empty (θ i))
  (beta : (i : Fin k) → N.Beta (P.expand (θ i)) (ρ i)) where

  related : (c : P.Code k) → N.Beta (P.expand (Action.replace θ c)) (R.replace ρ (P.expand c))
  related c = subst (λ t → N.Beta t (R.replace ρ (P.expand c))) (Action.expand-replace θ c)
    (Algebra.beta-replace-images (λ i → P.expand (θ i)) ρ beta (P.expand c))

  typing : (c : P.Code k) {T : N.Term zero}
    → N.Typ N.empty (R.replace ρ (P.expand c)) T
    → N.Typ N.empty (P.expand (Action.replace θ c)) T
  typing (P.universe i) h = h
  typing (P.atom a) {T} h = subst (λ t → N.Typ N.empty t T) (Action.atom-replace ρ a) h
  typing (P.free i) h = N.conversion (snd (typed i))
    (snd (Preservation.type-correct N.wf-empty h))
    (Preservation.type-stability N.wf-empty (snd (typed i)) h (beta i))
  typing (P.apply f x) h with Inversion.app-inversion h
  ... | A , B , hf , hx , e = N.conversion (N.application (typing f hf) (typing x hx))
    (snd (Preservation.type-correct N.wf-empty h))
    (N.beta-trans (Algebra.beta-substitute-argument B (related x)) e)
