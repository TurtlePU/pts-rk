{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralSCompletedDomains where

-- Actual finite certificates; no supplied S-domain programs remain here.
open import PTSPrelude
open import FiniteSyntax using (Fin)
import NativeLiteralSThirdDomain as Third
import NativeLiteralSThirdExposures as Exposures
import NativeLiteralSFourthDomain as Fourth
import NativeLiteralReplacement as Replacement

third : (a b c : Nat) (e : Fin 4) → Replacement.Program (Exposures.third a b c e)
third a b c e = Exposures.Build.certificate a b c
  (Third.Build.code a b c) (Third.Build.typed a b c) (Third.Build.forward a b c) e

fourth-full : (a b c : Nat) → Replacement.Program (Fourth.fourth a b c)
fourth-full a b c = Fourth.Build.full a b c
  (Third.Build.code a b c) (Third.Build.typed a b c) (Third.Build.forward a b c)
