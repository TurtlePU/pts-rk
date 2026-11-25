{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralSThirdExposures where

-- Lower the three exposed binders of an actual third-domain program.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueBasis as Basis
import CatalogueStages as St
import NativeCatalogueTelescope as Telescope
import NativeLiteralPrograms as P
import NativeLiteralSCompositionStart as Start
import NativeLiteralSProductFirstTable as First
import NativeLiteralSProductMetadata as Meta
import NativeLiteralDoubleProductInput as Input
import NativeLiteralSThreePrefixFolding as Fold
import NativeLiteralConstantDomain as CD
import NativeLiteralReplacement as Replacement
import NativeTyping as N
import NativePreservation as Pres
import BoundedReduction as R

third : (a b c : Nat) → Fin 4 → St.Scheme
third a b c e = St.domain-prefix (Basis.S a b c) (fsuc (fsuc (fsuc fzero))) e

module Build (a b c : Nat) (s3 : P.Code zero)
  (h3 : N.Typ N.empty (P.expand s3) (Telescope.declared-type (third a b c (fsuc (fsuc (fsuc fzero))))))
  (p3 : R.Steps (P.expand s3) (Telescope.subject (third a b c (fsuc (fsuc (fsuc fzero)))))) where
  k = max (suc a) (suc b)
  s = max (suc a) (max (suc b) c)
  r2 = max (suc k) s
  r1 = max (suc (suc a)) r2
  D : P.Code zero
  D = Start.Build.G a b c First.s1
  hD : N.Typ N.empty (P.expand D) (Meta.sort₂ a b k)
  hD = Start.Build.hG a b c First.s1
  source = Start.Build.source a b c First.s1
  path = Start.Build.source-forward a b c First.s1
  h-source = Pres.subject-reductions N.wf-empty hD path
  hF : N.Typ N.empty (P.expand s3) (Input.input a b k s source)
  hF = N.conversion h3
    (Input.input-sorted {a = a} {b = b} {d = k} {e = s} h-source) (CD.beta-rounds 4 refl)
  body : N.Term 3
  body = R.pi (R.var (fsuc (fsuc fzero)))
    (R.pi (R.app (R.var (fsuc (fsuc fzero))) (R.var fzero))
      (R.app (R.app (R.var (fsuc (fsuc fzero))) (R.var (fsuc fzero))) (R.var fzero)))
  code2 code1 code0 : P.Code zero
  code2 = Fold.Build.code2 a b c s s3 hF
  code1 = Fold.Build.code1 a b c s s3 hF
  code0 = Fold.Build.code0 a b c s s3 hF
  typed2 = Fold.Build.typed2 a b c s s3 hF
  typed1 = Fold.Build.typed1 a b c s s3 hF
  typed0 = Fold.Build.typed0 a b c s s3 hF
  forward2 : R.Steps (P.expand code2) (Telescope.subject (third a b c (fsuc (fsuc fzero))))
  forward2 = Fold.Build.forward2 a b c s s3 hF {body = body} p3
  forward1 : R.Steps (P.expand code1) (Telescope.subject (third a b c (fsuc fzero)))
  forward1 = Fold.Build.forward1 a b c s s3 hF {body = body} p3
  forward0 : R.Steps (P.expand code0) (Telescope.subject (third a b c fzero))
  forward0 = Fold.Build.forward0 a b c s s3 hF {body = body} p3
  certificate : (e : Fin 4) → Replacement.Program (third a b c e)
  certificate e = St.fin-cases (λ i → Replacement.Program (third a b c i)) e
    (Replacement.from-open (third a b c fzero) code0 (_ , typed0) forward0)
    (λ e1 → St.fin-cases (λ i → Replacement.Program (third a b c (fsuc i))) e1
      (Replacement.from-open (third a b c (fsuc fzero)) code1 (_ , typed1) forward1)
      (λ e2 → St.fin-cases (λ i → Replacement.Program (third a b c (fsuc (fsuc i)))) e2
        (Replacement.from-open (third a b c (fsuc (fsuc fzero))) code2 (_ , typed2) forward2)
        (λ e3 → St.fin-cases (λ i → Replacement.Program (third a b c (fsuc (fsuc (fsuc i))))) e3
          (Replacement.from-open (third a b c (fsuc (fsuc (fsuc fzero)))) s3 (_ , h3) p3) (λ ()))))
