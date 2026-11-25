{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralSFourthLowerDomain where

open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import CatalogueBasis as Basis
import CatalogueStages as St
import NativeCatalogueTelescope as Telescope
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralSSecondDomain as S2
import NativeLiteralSFourthLowerMetadata as Meta
import NativeLiteralSFourthLowerResult as Result
import NativeLiteralSThirdDomain as Third
import NativeLiteralDoubleApplyInstance as Apply
import NativeLiteralConstantDomain as CD
import NativeLiteralReplacement as Replacement
import NativeTyping as N
import NativeLeibniz as L
import NativePreservation as Pres
import NativeConfluence as Conf
import BoundedReduction as R

third : Nat → Nat → Nat → St.Scheme
third a b c = St.domain-prefix (Basis.S a b c) (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero)))
fourth : Nat → Nat → Nat → St.Scheme
fourth a b c = St.domain-prefix (Basis.S a b c) (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero)))

module Build (a b c : Nat) where
  s3 = Third.Build.code a b c
  s3-typed = Third.Build.typed a b c
  s3-forward = Third.Build.forward a b c
  private
    module M = Meta.OnDomain a b c (S2.Build.code a b c) (S2.Build.precise a b c)
      (Telescope.subject (S2.Build.scheme a b c)) (S2.Build.forward a b c)
    X A : N.Term zero
    X = R.U a
    A = At.subject (At.I6 a b)
    hX : N.Typ N.empty X (R.U zero)
    hX = N.universe a
    hA : N.Typ N.empty A (L.arrow X (R.U (suc a)))
    hA = At.scheme-typed N.empty (At.I6 a b)

  module First where
    private
      B C f g : N.Term zero
      B = M.H-constant-normal
      C = M.C₁-normal
      f = M.mapped-normal
      g = Result.Build.normal a b c
      module T = Apply.Targets zero (suc a) M.rH M.rR X A B C f g
      hB : N.Typ N.empty B T.B-type
      hB = N.conversion
        (Pres.subject-reductions N.wf-empty M.H-constant-typed M.H-constant-forward)
        (T.B-sorted hX hA) (CD.beta-rounds 4 refl)
      hC : N.Typ N.empty C T.C-type
      hC = N.conversion
        (Pres.subject-reductions N.wf-empty M.C₁-precise M.C₁-forward)
        (T.C-sorted hX hA hB) (CD.beta-rounds 8 refl)
      hf : N.Typ N.empty f T.f-type
      hf = N.conversion
        (Pres.subject-reductions N.wf-empty M.mapped-typed M.mapped-forward)
        (T.f-sorted hX hA hB hC)
        (N.beta-trans (Conf.steps-beta M.mapped-classifier-forward) (CD.beta-rounds 8 refl))
      hg : N.Typ N.empty g T.g-type
      hg = N.conversion
        (Pres.subject-reductions N.wf-empty (Result.Build.typed a b c) (Result.Build.forward a b c))
        (T.g-sorted hX hA hB) (CD.beta-rounds 8 refl)
      native : T.Typing
      native = T.native-inputs hX hA hB hC hf hg
      pX : Apply.Forward X
      pX = Apply.forward-program (P.universe a) (_ , hX) R.done
      pA : Apply.Forward A
      pA = Apply.forward-program (P.atom (At.I6 a b)) (_ , hA) R.done
      pB : Apply.Forward B
      pB = Apply.forward-program M.H-constant (_ , M.H-constant-typed) M.H-constant-forward
      pC : Apply.Forward C
      pC = Apply.forward-program M.C₁ M.C₁-typed M.C₁-forward
      pf : Apply.Forward f
      pf = Apply.forward-program M.mapped (_ , M.mapped-typed) M.mapped-forward
      pg : Apply.Forward g
      pg = Apply.forward-program (Result.Build.code a b c) (_ , Result.Build.typed a b c)
        (Result.Build.forward a b c)
      Hc : Apply.Convertible T.hc
      Hc = Apply.converted-program M.Hc₁ (_ , M.Hc₁-typed)
        (N.beta-trans (Conf.steps-beta M.Hc₁-forward) (CD.beta-rounds 8 refl))
      Hf : Apply.Convertible T.hf
      Hf = Apply.converted-program M.Hf₁ (_ , M.Hf₁-typed)
        (N.beta-trans (Conf.steps-beta M.Hf₁-forward) (CD.beta-rounds 8 refl))
      Hg : Apply.Convertible T.hg
      Hg = Apply.converted-program M.Hg₁ (_ , M.Hg₁-typed)
        (N.beta-trans (Conf.steps-beta M.Hg₁-forward) (CD.beta-rounds 8 refl))
    code : P.Code zero
    code = Apply.Instance.code zero (suc a) M.rH M.rR X A B C f g native pX pA pB pC pf pg Hc Hf Hg
    classifier : N.Term zero
    classifier = T.classifier
    typed : N.Typ N.empty (P.expand code) classifier
    typed = Apply.Instance.typed zero (suc a) M.rH M.rR X A B C f g native pX pA pB pC pf pg Hc Hf Hg
    normal : N.Term zero
    normal = R.rounds 8 T.normal
    forward : R.Steps (P.expand code) normal
    forward = R.steps-trans
      (Apply.Instance.forward zero (suc a) M.rH M.rR X A B C f g native pX pA pB pC pf pg Hc Hf Hg)
      (R.rounds-sound 8 T.normal)

  module Second where
    private
      B C f g : N.Term zero
      B = M.g-domain-normal
      C = M.C₂-normal
      f = First.normal
      g = Telescope.subject (third a b c)
      module T = Apply.Targets zero (suc a) M.rG M.rB X A B C f g
      hB : N.Typ N.empty B T.B-type
      hB = N.conversion
        (Pres.subject-reductions N.wf-empty M.g-domain-typed M.g-domain-forward)
        (T.B-sorted hX hA) (CD.beta-rounds 4 refl)
      hC : N.Typ N.empty C T.C-type
      hC = N.conversion
        (Pres.subject-reductions N.wf-empty (snd M.C₂-typed) M.C₂-forward)
        (T.C-sorted hX hA hB)
        (N.beta-trans (Conf.steps-beta M.C₂-classifier-forward) (CD.beta-rounds 8 refl))
      hf : N.Typ N.empty f T.f-type
      hf = N.conversion (Pres.subject-reductions N.wf-empty First.typed First.forward)
        (T.f-sorted hX hA hB hC) (CD.beta-rounds 16 refl)
      hg : N.Typ N.empty g T.g-type
      hg = N.conversion (Telescope.scheme-typed N.empty (third a b c))
        (T.g-sorted hX hA hB) (CD.beta-rounds 8 refl)
      native : T.Typing
      native = T.native-inputs hX hA hB hC hf hg
      pX : Apply.Forward X
      pX = Apply.forward-program (P.universe a) (_ , hX) R.done
      pA : Apply.Forward A
      pA = Apply.forward-program (P.atom (At.I6 a b)) (_ , hA) R.done
      pB : Apply.Forward B
      pB = Apply.forward-program M.g-domain (_ , M.g-domain-typed) M.g-domain-forward
      pC : Apply.Forward C
      pC = Apply.forward-program M.C₂ M.C₂-typed M.C₂-forward
      pf : Apply.Forward f
      pf = Apply.forward-program First.code (_ , First.typed) First.forward
      pg : Apply.Forward g
      pg = Apply.forward-program s3 (_ , s3-typed) s3-forward
      Hc : Apply.Convertible T.hc
      Hc = Apply.converted-program M.Hc₂ (_ , M.Hc₂-typed)
        (N.beta-trans (Conf.steps-beta M.Hc₂-forward) (CD.beta-rounds 8 refl))
      Hf : Apply.Convertible T.hf
      Hf = Apply.converted-program M.Hf₂ (_ , M.Hf₂-typed)
        (N.beta-trans (Conf.steps-beta M.Hf₂-forward) (CD.beta-rounds 8 refl))
      Hg : Apply.Convertible T.hg
      Hg = Apply.converted-program M.Hg₂ (_ , M.Hg₂-typed)
        (N.beta-trans (Conf.steps-beta M.Hg₂-forward) (CD.beta-rounds 8 refl))
    code : P.Code zero
    code = Apply.Instance.code zero (suc a) M.rG M.rB X A B C f g native pX pA pB pC pf pg Hc Hf Hg
    typed : P.Typed N.empty code
    typed = _ , Apply.Instance.typed zero (suc a) M.rG M.rB X A B C f g native pX pA pB pC pf pg Hc Hf Hg
    forward : R.Steps (P.expand code) (Telescope.subject (fourth a b c))
    forward = R.steps-trans
      (Apply.Instance.forward zero (suc a) M.rG M.rB X A B C f g native pX pA pB pC pf pg Hc Hf Hg)
      (R.rounds-sound 16 T.normal)

  code = Second.code
  typed = Second.typed
  forward = Second.forward
  full : Replacement.Program (fourth a b c)
  full = Replacement.from-open (fourth a b c) code typed forward

  precisely-typed : N.Typ N.empty (P.expand code) (Telescope.declared-type (fourth a b c))
  precisely-typed = P.retype-forward {t = code} N.wf-empty typed (Telescope.scheme-typed N.empty (fourth a b c)) forward
