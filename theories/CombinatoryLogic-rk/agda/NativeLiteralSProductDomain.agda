{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralSProductDomain where

open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralSSecondDomain as S2
import NativeLiteralPolymorphicMap as Map
import NativeLiteralVaryingComposition as VC
import NativeLiteralAppliedComposition as Apply
import NativeLiteralConstantDomain as CD
import NativeTyping as N
import NativeLeibniz as L
import DependentCombinatoryReadback as Read
import BoundedReduction as R

-- An exact native congruence, kept generic before program specialization.
two-application : (a b : Nat) (f g : N.Term zero) → N.Term zero
two-application a b f g = R.lam (R.U a)
  (R.lam (R.app (At.subject (At.I6 a b)) (R.var fzero))
    (R.app (R.app (R.shift (R.shift f)) (R.var (fsuc fzero)))
      (R.app (R.app (R.shift (R.shift g)) (R.var (fsuc fzero))) (R.var fzero))))
two-application-steps : (a b : Nat) (f f′ g g′ : N.Term zero)
  → R.Steps f f′ → R.Steps g g′
  → R.Steps (two-application a b f g) (two-application a b f′ g′)
two-application-steps a b f f′ g g′ p q = R.steps-lam R.done (R.steps-lam R.done
  (R.steps-app (R.steps-app (Read.rename-steps fsuc (Read.rename-steps fsuc p)) R.done)
    (R.steps-app (R.steps-app (Read.rename-steps fsuc (Read.rename-steps fsuc q)) R.done) R.done)))

module AtSort (a b c q : Nat) where
  d = suc a
  r = max (suc a) (suc (suc b))
  X Y D E : P.Code zero
  X = P.universe a
  Y = P.atom (At.I6 a b)
  D = P.atom (At.I6 a (suc b))
  E = P.atom (At.P4 a r)
  module F where
    code = S2.Build.code a (suc b) q
    typed = S2.Build.precise a (suc b) q
    forward = S2.Build.forward a (suc b) q
  module G where
    code = Map.SortMap.code a b c {n = zero}
    typed = Map.SortMap.typed a b c N.empty
    normal = Map.SortMap.product-normal a b c {n = zero}
    forward = Map.SortMap.product-forward a b c {n = zero}
  module Q where
    code = Apply.Instance.code zero d d zero X Y D E F.code G.code
    typed = Apply.Instance.typed zero d d zero X Y D E F.code G.code
    normal = Apply.Instance.normal zero d d zero X Y D E F.code G.code
    forward = Apply.Instance.forward zero d d zero X Y D E F.code G.code
  hX = N.universe {Γ = N.empty} a
  hY = At.scheme-typed N.empty (At.I6 a b)
  hD = At.scheme-typed N.empty (At.I6 a (suc b))
  hE = At.scheme-typed N.empty (At.P4 a r)
  hF = N.conversion F.typed (VC.input-sorted hX hD hE) (CD.beta-rounds 4 refl)
  hG = N.conversion G.typed (VC.input-sorted hX hY hD) (CD.beta-rounds 4 refl)
  code = Q.code
  classifier : N.Term zero
  classifier = R.pi (R.U a) (R.pi (R.pi (R.var fzero) (R.U b)) (R.U r))
  typed : N.Typ N.empty (P.expand code) classifier
  typed = N.conversion (Q.typed hX hY hD hE hF hG)
    (N.product (N.universe a) (N.product (L.arrow-sorted (N.lookup-var fzero) (N.universe b)) (N.universe r)))
    (CD.beta-rounds 4 refl)
  normal : N.Term zero
  normal = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
    (R.pi (R.var (fsuc fzero))
      (R.pi (R.pi (R.app (R.var (fsuc fzero)) (R.var fzero)) (R.U c)) (R.U q))))
  sourceF : N.Term zero
  sourceF = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U (suc b)))
    (R.pi (R.var (fsuc fzero)) (R.pi (R.app (R.var (fsuc fzero)) (R.var fzero)) (R.U q))))
  forward : R.Steps (P.expand code) normal
  forward = R.steps-trans Q.forward
    (R.steps-trans (two-application-steps a b (P.expand F.code) sourceF (P.expand G.code) G.normal F.forward G.forward)
      (R.rounds-sound 8 (two-application a b sourceF G.normal)))

-- The original product-domain entry is the zero-sort specialization.
module Build (a b c : Nat) where
  code = AtSort.code a b c zero
  classifier = AtSort.classifier a b c zero
  typed = AtSort.typed a b c zero
  normal = AtSort.normal a b c zero
  forward = AtSort.forward a b c zero
