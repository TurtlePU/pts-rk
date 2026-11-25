{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalizerRepresentationTransfer where

-- This final admissibility bridge remains CONDITIONAL on the actual source
-- Readout. The cost obstruction alone must not be reported as proving that
-- every implementation of the principal normal model supplies Implements.
-- Here an ordinary Readout derives the missing raw Typ/Coherent facts and
-- relates its actual direct normalization to the independently quoted value.
open import PTSPrelude
import CombinatoryFixedEvaluator as F
import CombinatoryNormalRepresentationObstruction as Representation
import CombinatoryRealizationRawSoundness as Sound
import CombinatoryChurchInput as Input
import CombinatoryChurchTyping as Typing
import CombinatoryChurchEncodingSound as Church
import CombinatoryChurchSurface as Surface
import SKSourceEquality as View
import PTSNormal as P
import PTSNormalAdequacy as A
import NativeTyping as N
import NativeConfluence as Confluence

module FromReadout (readout : Sound.Readout) where
  private module Source = Input.FromReadout readout

  agrees : (p : F.Problem) → Source.normalize (F.pure p) ≡ Representation.canonical p
  agrees p = A.quotation-agreement P.ε code (Sound.Input.coherent (Source.input (F.pure p)))
    (Source.original-typed (F.pure p))
    ∙ A.reify-complete P.ε (Source.original-typed (F.pure p)) (Typing.closed-typed (F.pure p))
      (Confluence.steps-beta (Church.surface-steps (F.term p)))
    where code = Surface.close (View.forget (F.term p))

  module Candidate (program : F.Program) (output-rank : Nat) where
    private module Run = F.Run program
    private module Target = Representation.Candidate program output-rank

    RepresentsDirect : Set
    RepresentsDirect = (p : F.Problem) → N.Beta (Run.input (View.forget (F.term p)))
      (Representation.representation output-rank (Source.normalize (F.pure p)))

    implements : RepresentsDirect → Target.Implements
    implements direct p = subst (N.Beta (Run.input (View.forget (F.term p))))
      (cong (Representation.representation output-rank) (agrees p)) (direct p)
