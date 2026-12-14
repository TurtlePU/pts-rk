{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralSFourthExposures where

open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueBasis as Basis
import CatalogueStages as St
import NativeCatalogueTelescope as Telescope
import NativeLiteralPrograms as P
import NativeLiteralSCompositionStart as Start
import NativeLiteralSProductFirstTable as First
import NativeLiteralDoubleProductInput as Input
import NativeLiteralSThreePrefixFolding as Fold
import NativeLiteralSFourthLowerDomain as Lower
import NativeLiteralSCompletedDomains as Completed
import NativeLiteralConstantDomain as CD
import NativeLiteralReplacement as Replacement
import NativeTyping as N
import NativePreservation as Pres
import BoundedReduction as R

fourth : (a b c : Nat) → Fin 5 → St.Scheme
fourth a b c e = St.domain-prefix (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc fzero)))) e

module Build (a b c : Nat) where
  k = max (suc a) (suc b)
  rF = max (suc a) (max (suc b) c)
  rD = max (suc a) b
  q = max (suc rF) rD
  F : P.Code zero
  F = Lower.Build.code a b c
  source = Start.Build.source a b c First.s1
  source-typed = Pres.subject-reductions N.wf-empty (Start.Build.hG a b c First.s1)
    (Start.Build.source-forward a b c First.s1)
  hF : N.Typ N.empty (P.expand F) (Input.input a b k q source)
  hF = N.conversion (Lower.Build.precisely-typed a b c)
    (Input.input-sorted {a = a} {b = b} {d = k} {e = q} source-typed) (CD.beta-rounds 4 refl)
  body : N.Term 3
  body = R.pi
    (R.pi (R.var (fsuc (fsuc fzero)))
      (R.pi (R.app (R.var (fsuc (fsuc fzero))) (R.var fzero))
        (R.app (R.app (R.var (fsuc (fsuc fzero))) (R.var (fsuc fzero))) (R.var fzero))))
    (R.pi (R.var (fsuc (fsuc (fsuc fzero))))
      (R.app (R.var (fsuc (fsuc (fsuc fzero)))) (R.var fzero)))
  code2 code1 code0 : P.Code zero
  code2 = Fold.Build.code2 a b c q F hF
  code1 = Fold.Build.code1 a b c q F hF
  code0 = Fold.Build.code0 a b c q F hF
  typed2 = Fold.Build.typed2 a b c q F hF
  typed1 = Fold.Build.typed1 a b c q F hF
  typed0 = Fold.Build.typed0 a b c q F hF
  forward2 : R.Steps (P.expand code2) (Telescope.subject (fourth a b c (fsuc (fsuc fzero))))
  forward2 = Fold.Build.forward2 a b c q F hF {body = body} (Lower.Build.forward a b c)
  forward1 : R.Steps (P.expand code1) (Telescope.subject (fourth a b c (fsuc fzero)))
  forward1 = Fold.Build.forward1 a b c q F hF {body = body} (Lower.Build.forward a b c)
  forward0 : R.Steps (P.expand code0) (Telescope.subject (fourth a b c fzero))
  forward0 = Fold.Build.forward0 a b c q F hF {body = body} (Lower.Build.forward a b c)
  certificate : (e : Fin 5) → Replacement.Program (fourth a b c e)
  certificate e = St.fin-cases (λ i → Replacement.Program (fourth a b c i)) e
    (Replacement.from-open (fourth a b c fzero) code0 (_ , typed0) forward0)
    (λ e1 → St.fin-cases (λ i → Replacement.Program (fourth a b c (fsuc i))) e1
      (Replacement.from-open (fourth a b c (fsuc fzero)) code1 (_ , typed1) forward1)
      (λ e2 → St.fin-cases (λ i → Replacement.Program (fourth a b c (fsuc (fsuc i)))) e2
        (Replacement.from-open (fourth a b c (fsuc (fsuc fzero))) code2 (_ , typed2) forward2)
        (λ e3 → St.fin-cases (λ i → Replacement.Program (fourth a b c (fsuc (fsuc (fsuc i))))) e3
          (Lower.Build.full a b c)
          (λ e4 → St.fin-cases (λ i → Replacement.Program (fourth a b c (fsuc (fsuc (fsuc (fsuc i)))))) e4
            (Completed.fourth-full a b c) (λ ())))))
