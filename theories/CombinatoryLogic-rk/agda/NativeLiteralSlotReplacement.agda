{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralSlotReplacement where

-- Substitute originally typed literal programs for closed native template
-- slots. The supplied forward paths preserve exact annotated subjects.
open import PTSPrelude
open import FiniteSyntax using (Fin)
import NativeLiteralPrograms as P
import NativeLiteralProgramSubstitution as Action
import NativeTyping as N
import NativeInversion as Inversion
import NativePreservation as Preservation
import NativeConfluence as Confluence
import NativeAlgebra as Algebra
import BoundedReduction as R

module Apply {k : Nat} (ρ : Fin k → N.Term zero) (θ : Fin k → P.Code zero)
  (typed : (i : Fin k) → P.Typed N.empty (θ i))
  (step : (i : Fin k) → R.Steps (P.expand (θ i)) (ρ i)) where

  forward : (c : P.Code k) → R.Steps (P.expand (Action.replace θ c)) (R.replace ρ (P.expand c))
  forward (P.universe i) = R.done
  forward (P.atom h) = subst (R.Steps _) (sym (Action.atom-replace ρ h)) R.done
  forward (P.free i) = step i
  forward (P.apply f x) = R.steps-app (forward f) (forward x)

  -- The typing of each unreduced replacement is supplied independently.
  -- Preservation identifies the type of its native slot; uniqueness compares
  -- that type with the one exposed by the caller's original typing proof.
  typing : (c : P.Code k) {T : N.Term zero}
    → N.Typ N.empty (R.replace ρ (P.expand c)) T
    → N.Typ N.empty (P.expand (Action.replace θ c)) T
  typing (P.universe i) h = h
  typing (P.atom a) {T} h = subst (λ t → N.Typ N.empty t T) (Action.atom-replace ρ a) h
  typing (P.free i) h = N.conversion (snd (typed i))
    (snd (Preservation.type-correct N.wf-empty h))
    (Inversion.uniqueness
      (Preservation.subject-reductions N.wf-empty (snd (typed i)) (step i)) h)
  typing (P.apply f x) h with Inversion.app-inversion h
  ... | A , B , hf , hx , e = N.conversion (N.application (typing f hf) (typing x hx))
    (snd (Preservation.type-correct N.wf-empty h))
    (N.beta-trans (Algebra.beta-substitute-argument B (Confluence.steps-beta (forward x))) e)
