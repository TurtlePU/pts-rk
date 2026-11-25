{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralSSecondDomain where

-- All three exposure positions of S's third declaration.
open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import CatalogueBasis as Basis
import CatalogueStages as St
import NativeCatalogueTelescope as Telescope
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralConstantDomain as CD
import NativeLiteralSClassifierFamilies as Map
import NativeLiteralPolymorphicMap as PolyMap
import NativeLiteralComposition as Comp
import NativeLiteralVaryingComposition as VC
import NativeLiteralVaryingFamily as VF
import NativeLiteralProductFamily as Product
import NativeLiteralArrow as Arrow
import NativeLiteralReplacement as Replacement
import NativeTyping as N
import NativeLeibniz as L
import BoundedReduction as R

module Build (a b c : Nat) where
  d = suc a
  r = max (suc a) (suc b)
  target-rank = suc d
  domain : P.Code zero
  domain = P.universe a
  D : P.Code zero
  D = P.atom (At.I6 a b)
  E : P.Code zero
  E = P.atom (At.I6 a (suc b))
  F : P.Code zero
  F = P.atom (At.P4 a r)
  h : P.Code zero
  h = P.atom (At.P1 a (suc b))
  module Compose = VC.Instance zero d d zero domain D E F h
  module Target = Comp.Instance.Applied zero zero zero domain (P.universe d)
    (P.universe target-rank) (P.apply (Arrow.CodomainFirst.code d zero) (P.universe r)) D
  module Classifier = VF.Instance zero (Map.MapType.rank a b) target-rank
    domain (Map.MapType.code a b) Target.program
  s = P.atom {n = zero} (At.S1 zero (Map.MapType.rank a b) target-rank zero)
  p1 = P.apply s domain
  p2 = P.apply p1 (Map.MapType.code a b)
  p3 = P.apply p2 Classifier.code
  p4 = P.apply p3 Compose.code
  code = P.apply p4 (PolyMap.SortMap.code a b c)
  compose-typed = Compose.typed (N.universe a)
    (At.scheme-typed N.empty (At.I6 a b))
    (At.scheme-typed N.empty (At.I6 a (suc b)))
    (At.scheme-typed N.empty (At.P4 a r))
    (N.conversion (At.scheme-typed N.empty (At.P1 a (suc b)))
      (N.product (N.universe a) (L.arrow-sorted
        (L.arrow-apply (L.weaken-arrow (At.scheme-typed N.empty (At.I6 a (suc b)))) (N.lookup-var fzero))
        (L.arrow-apply (L.weaken-arrow (At.scheme-typed N.empty (At.P4 a r))) (N.lookup-var fzero))))
      (CD.beta-rounds 2 refl))
  target-typed = Target.program-typed (N.universe a) (N.universe d) (N.universe target-rank)
    (N.application (Arrow.CodomainFirst.typed d zero N.empty N.wf-empty) (N.universe r))
    (At.scheme-typed N.empty (At.I6 a b))
  classifier-typed = Classifier.typed (N.universe a) (Map.MapType.typed a b N.empty N.wf-empty) target-typed
  typed : P.Typed N.empty code
  typed = h5
    where
    h0 : P.Typed N.empty s
    h0 = At.classifier (At.S1 zero (Map.MapType.rank a b) target-rank zero) ,
      At.scheme-typed N.empty (At.S1 zero (Map.MapType.rank a b) target-rank zero)
    h1 : P.Typed N.empty p1
    h1 = P.apply-forward {f = s} {x = domain} N.wf-empty h0 (N.universe a) R.done N.beta-refl
    h2 : P.Typed N.empty p2
    h2 = P.apply-forward {f = p1} {x = Map.MapType.code a b} N.wf-empty h1
      (Map.MapType.typed a b N.empty N.wf-empty) (R.rounds-sound 2 (P.expand p1)) (CD.beta-rounds 64 refl)
    h3 : P.Typed N.empty p3
    h3 = P.apply-forward {f = p2} {x = Classifier.code} N.wf-empty h2 classifier-typed
      (R.rounds-sound 64 (P.expand p2)) (CD.beta-rounds 64 refl)
    h4 : P.Typed N.empty p4
    h4 = P.apply-forward {f = p3} {x = Compose.code} N.wf-empty h3 compose-typed
      (R.rounds-sound 64 (P.expand p3)) (CD.beta-rounds 64 refl)
    h5 : P.Typed N.empty code
    h5 = P.apply-forward {f = p4} {x = PolyMap.SortMap.code a b c} N.wf-empty h4
      (PolyMap.SortMap.typed a b c N.empty) (R.rounds-sound 64 (P.expand p4)) (CD.beta-rounds 64 refl)
  scheme = St.domain-prefix (Basis.S a b c) (fsuc (fsuc fzero)) (fsuc (fsuc fzero))
  forward : R.Steps (P.expand code) (Telescope.subject scheme)
  forward = R.rounds-sound 64 (P.expand code)
  full : Replacement.Program scheme
  full = Replacement.from-open scheme code typed forward
  precise : N.Typ N.empty (P.expand code) (Telescope.declared-type scheme)
  precise = P.retype-forward {t = code} N.wf-empty typed (Telescope.scheme-typed N.empty scheme) forward

  module One = Product.Instance zero (suc a) r domain D code
  one-scheme = St.domain-prefix (Basis.S a b c) (fsuc (fsuc fzero)) (fsuc fzero)
  one-typed = One.typed (N.universe a) (At.scheme-typed N.empty (At.I6 a b))
    (N.conversion precise
      (N.product (N.universe a) (N.product
        (L.arrow-apply (L.weaken-arrow (At.scheme-typed N.empty (At.I6 a b))) (N.lookup-var fzero))
        (N.universe r))) (CD.beta-rounds 2 refl))
  one-forward : R.Steps (P.expand One.code) (Telescope.subject one-scheme)
  one-forward = R.rounds-sound 64 (P.expand One.code)
  one : Replacement.Program one-scheme
  one = Replacement.from-open one-scheme One.code (_ , one-typed) one-forward

  zero-code = P.apply (P.apply (P.atom (At.P1 zero (max (suc (suc a)) r))) domain) One.code
  zero-scheme = St.domain-prefix (Basis.S a b c) (fsuc (fsuc fzero)) fzero
  zero-typed = N.application (N.application
    (At.scheme-typed N.empty (At.P1 zero (max (suc (suc a)) r))) (N.universe a)) one-typed
  zero-forward : R.Steps (P.expand zero-code) (Telescope.subject zero-scheme)
  zero-forward = R.rounds-sound 64 (P.expand zero-code)
  zero-program : Replacement.Program zero-scheme
  zero-program = Replacement.from-open zero-scheme zero-code (_ , zero-typed) zero-forward
