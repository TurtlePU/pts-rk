{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralSFifthDomains where

-- Actual fifth-domain replacements. The canonical source programs have
-- independently proved original raw typing; support excludes every S5 atom,
-- so replacement only invokes the already constructed S0-S4 certificates.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueBasis as Basis
import CatalogueStages as St
import CombinatoryCanonicalStages as Canonical
import CombinatoryCanonicalSupport as Support
import CombinatoryCanonicalSFifth as Realization
import NativeLiteralCanonicalReplacement as Replace
import NativeLiteralReplacement as Rep
import BoundedReduction as R

fifth : (a b c : Nat) → Fin 6 → St.Scheme
fifth a b c e = St.domain-prefix (Basis.S a b c)
  (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) e

certificate : (a b c : Nat) (e : Fin 6) → Rep.Program (fifth a b c e)
certificate a b c e = Rep.program
  (Replace.translate (Canonical.stage (fifth a b c e)) (Support.fifth a b c e))
  (Replace.typing (Canonical.stage (fifth a b c e)) (Support.fifth a b c e)
    (Realization.Actual.typed a b c e))
  (R.steps-trans (Replace.forward (Canonical.stage (fifth a b c e)) (Support.fifth a b c e))
    (Realization.Actual.forward a b c e))
