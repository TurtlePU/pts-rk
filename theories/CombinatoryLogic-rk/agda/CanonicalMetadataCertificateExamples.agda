{-# OPTIONS --cubical --safe --guardedness #-}
module CanonicalMetadataCertificateExamples where

-- Entire canonical-grammar AND metadata-typing certificates compute equally
-- from different original derivations, not merely their code projections.
open import PTSPrelude
open import Cubical.Data.Unit using (tt)
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalMetadata as Canon
import CombinatoryMetadataTyping as Meta
import CombinatoryMetadataDecision as Decide
import NativeTyping as Native
import FiniteSyntax as Fin
private module T = A.Syntax A.CatalogueAtom

private
  Δ : C.Context zero
  Δ ()

  id-code : T.Code zero
  id-code = C.compile-fixed Δ 0 (T.universe 0) (T.var Fin.fzero)

  id-normal : Canon.Canonical Δ id-code
  id-normal = Canon.function 0 (T.universe 0) (T.var Fin.fzero)
    (Canon.universe 0) (Canon.neutral (Canon.free Fin.fzero))

  direct converted : Meta.Proper Native.empty id-normal
  direct = Native.universe 0 , tt , tt
  converted = Native.conversion (Native.universe 0) (Native.universe 0) Native.beta-refl , tt , tt

whole-function-history-refl : Decide.reconstruct Native.wf-empty id-normal direct
  ≡ Decide.reconstruct Native.wf-empty id-normal converted
whole-function-history-refl = refl
