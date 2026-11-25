{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralSFourthLowerMetadata where

-- Actual type-valued programs for the two applications in the fourth domain.
open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralDoubleMap as Map
import NativeLiteralDoubleTypeMap as TM
import NativeLiteralDoubleConstant as Constant
import NativeLiteralOrdinaryMapOperator as Operator
import NativeLiteralConstantDomain as CD
import NativeLiteralComposition as Comp
import NativeLiteralDependentComposition as Dep
import NativeLiteralProductFamily as Product
import NativeTyping as N
import NativeCatalogueTelescope as Telescope
import NativeAlgebra as A
import NativeLeibniz as L
import NativeConfluence as Conf
import BoundedReduction as R
import DependentCombinatoryReadback as Read


mapped-body : (a b : Nat) → N.Term zero → N.Term zero → N.Term zero
mapped-body a b H V = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
  (R.app (R.shift (R.shift H))
    (R.app (R.app (R.shift (R.shift V)) (R.var (fsuc fzero))) (R.var fzero))))

private
  abstract
    type-map-forward : (a b : Nat) {h G H V : N.Term zero}
      → R.Steps h H → R.Steps G V
      → R.Steps
        (R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
          (R.app (R.shift (R.shift h))
            (R.app (R.app (R.shift (R.shift G)) (R.var (fsuc fzero))) (R.var fzero)))))
        (R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
          (R.app (R.shift (R.shift H))
            (R.app (R.app (R.shift (R.shift V)) (R.var (fsuc fzero))) (R.var fzero)))))
    type-map-forward a b p q = R.steps-lam R.done (R.steps-lam R.done
      (R.steps-app (Read.rename-steps fsuc (Read.rename-steps fsuc p))
        (R.steps-app (R.steps-app (Read.rename-steps fsuc (Read.rename-steps fsuc q)) R.done) R.done)))

private
  abstract
    map-classifier-forward : (a b : Nat) {h G H V : N.Term zero}
      → R.Steps h H → R.Steps G V
      → R.Steps (Map.output a b h G) (Map.output a b H V)
    map-classifier-forward a b p q = R.steps-pi R.done (R.steps-pi R.done
      (R.steps-app (Read.rename-steps fsuc (Read.rename-steps fsuc p))
        (R.steps-app (R.steps-app (Read.rename-steps fsuc (Read.rename-steps fsuc q)) R.done) R.done)))
    family-convert : ∀ {r} {D F t : N.Term zero} {B : N.Term 1}
      → N.Typ N.empty D (R.U zero) → N.Typ N.empty F (L.arrow D (R.U r))
      → N.Typ N.empty t (R.pi D B) → R.Steps F (R.lam D B)
      → N.Typ N.empty t (Dep.family D F)
    family-convert hD hF ht p = N.conversion ht (Dep.family-sorted hD hF)
      (N.beta-sym (Conf.steps-beta (R.steps-pi R.done (P.opened-forward p))))

module TypeMap (a b d r : Nat) (h G : P.Code zero) where
  code : P.Code zero
  code = Map.Instance.code a b zero zero (P.universe d) (P.atom (At.P4 d r)) h G
  typed : N.Typ N.empty (P.expand h) (L.arrow (R.U d) (R.U r))
    → N.Typ N.empty (P.expand G) (Map.input a b (R.U d))
    → N.Typ N.empty (P.expand code) (Map.input a b (R.U r))
  typed hh hG = TM.Build.typed a b d r h G hh hG
  normal : N.Term zero
  normal = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
    (R.app (R.shift (R.shift (P.expand h)))
      (R.app (R.app (R.shift (R.shift (P.expand G))) (R.var (fsuc fzero))) (R.var fzero))))
  forward : R.Steps (P.expand code) normal
  forward = Map.Instance.forward a b zero zero (P.universe d) (P.atom (At.P4 d r)) h G
  mapped-forward : (H V : N.Term zero) → R.Steps (P.expand h) H → R.Steps (P.expand G) V
    → R.Steps (P.expand code)
      (R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
        (R.app (R.shift (R.shift H))
          (R.app (R.app (R.shift (R.shift V)) (R.var (fsuc fzero))) (R.var fzero)))))
  mapped-forward H V p q = R.steps-trans forward (type-map-forward a b {h = P.expand h} {G = P.expand G} {H = H} {V = V} p q)

  normalised-forward : (H V : N.Term zero) → R.Steps (P.expand h) H → R.Steps (P.expand G) V
    → R.Steps (P.expand code) (R.rounds 4 (mapped-body a b H V))
  normalised-forward H V p q = R.steps-trans (mapped-forward H V p q)
    (R.rounds-sound 4 (mapped-body a b H V))

module Fold (a b r : Nat) (C : P.Code zero) where
  code : P.Code zero
  code = Product.Instance.code zero (suc a) r (P.universe a) (P.atom (At.I6 a b)) C
  typed : N.Typ N.empty (P.expand C) (Map.input a b (R.U r))
    → N.Typ N.empty (P.expand code) (L.arrow (R.U a) (R.U (max (suc (suc a)) r)))
  typed hC = Product.Instance.typed zero (suc a) r (P.universe a) (P.atom (At.I6 a b)) C
    (N.universe a) (At.scheme-typed N.empty (At.I6 a b))
    (N.conversion hC (N.product (N.universe a) (N.product
      (L.arrow-apply (L.weaken-arrow (At.scheme-typed N.empty (At.I6 a b))) (N.lookup-var fzero)) (N.universe r)))
      (N.beta-sym (A.beta-pi N.beta-refl (A.beta-pi (N.beta-step R.beta) N.beta-refl))))
  target : N.Term zero → N.Term zero
  target V = R.rounds 4 (R.lam (R.U a) (R.pi (R.pi (R.var fzero) (R.U b))
    (R.app (R.app (R.shift (R.shift V)) (R.var (fsuc fzero))) (R.var fzero))))
  forward : (V : N.Term zero) → R.Steps (P.expand C) V → R.Steps (P.expand code) (target V)
  forward V p = R.steps-trans
    (Product.Instance.forward zero (suc a) r (P.universe a) (P.atom (At.I6 a b)) C)
    (R.steps-trans (R.steps-lam R.done
      (R.steps-pi (R.next R.beta R.done)
        (R.steps-app (R.steps-app (Read.rename-steps fsuc (Read.rename-steps fsuc p)) R.done) R.done)))
      (R.rounds-sound 4 _))

module OnDomain (a b c : Nat) (Cdom : P.Code zero)
  (hCdom : N.Typ N.empty (P.expand Cdom) (Map.input a b (R.U (max (suc a) (suc b)))))
  (Cdom-normal : N.Term zero) (Cdom-forward : R.Steps (P.expand Cdom) Cdom-normal) where
  rC = max (suc a) (suc b)
  rF = max (suc a) (max (suc b) c)
  rD = max (suc a) b
  rOutput = max (suc rF) rD
  rH = 1
  rG = suc rC
  rB = suc rC
  rR = max (suc rG) rB
  rO = max (suc rH) rR
  X Y H : P.Code zero
  X = P.universe a
  Y = P.atom (At.I6 a b)
  H = P.atom (At.P5 rF rOutput)
  hX : N.Typ N.empty (P.expand X) (R.U zero)
  hX = N.universe a
  hY : N.Typ N.empty (P.expand Y) (L.arrow (R.U a) (R.U (suc a)))
  hY = At.scheme-typed N.empty (At.I6 a b)
  hH : N.Typ N.empty (P.expand H) (R.U rH)
  hH = At.scheme-typed N.empty (At.P5 rF rOutput)
  g-domain r-family o-family : P.Code zero
  g-domain = TypeMap.code a b rC rG (P.atom (At.I6 rC rF)) Cdom
  r-family = TypeMap.code a b rC rR (Operator.Build.E.code rC rF rOutput) Cdom
  o-family = TypeMap.code a b rC rO (Operator.Build.family rC rF rOutput) Cdom
  g-domain-typed : N.Typ N.empty (P.expand g-domain) (Map.input a b (R.U rG))
  g-domain-typed = TypeMap.typed a b rC rG (P.atom (At.I6 rC rF)) Cdom
    (At.scheme-typed N.empty (At.I6 rC rF)) hCdom
  r-family-typed : N.Typ N.empty (P.expand r-family) (Map.input a b (R.U rR))
  r-family-typed = TypeMap.typed a b rC rR (Operator.Build.E.code rC rF rOutput) Cdom
    (Operator.Build.E.typed rC rF rOutput) hCdom
  o-family-typed : N.Typ N.empty (P.expand o-family) (Map.input a b (R.U rO))
  o-family-typed = TypeMap.typed a b rC rO (Operator.Build.family rC rF rOutput) Cdom
    (Operator.Build.family-typed rC rF rOutput) hCdom
  mapped : P.Code zero
  mapped = Map.Instance.code a b zero rO (P.universe rC)
    (Operator.Build.family rC rF rOutput) (Operator.Build.code rC rF rOutput) Cdom
  mapped-typed = Map.Instance.typed a b zero rO (P.universe rC)
    (Operator.Build.family rC rF rOutput) (Operator.Build.code rC rF rOutput) Cdom
    (N.universe rC) (Operator.Build.family-typed rC rF rOutput)
    (Operator.Build.typed-family rC rF rOutput) hCdom

  g-domain-normal = R.rounds 4 (mapped-body a b (At.subject (At.I6 rC rF)) Cdom-normal)
  r-family-normal = R.rounds 4 (mapped-body a b
    (Operator.Build.E.normal rC rF rOutput) Cdom-normal)
  o-family-normal = R.rounds 4 (mapped-body a b (Operator.Build.family-normal rC rF rOutput) Cdom-normal)
  g-domain-forward : R.Steps (P.expand g-domain) g-domain-normal
  g-domain-forward = TypeMap.normalised-forward a b rC rG (P.atom (At.I6 rC rF)) Cdom
    (At.subject (At.I6 rC rF)) Cdom-normal R.done Cdom-forward
  r-family-forward : R.Steps (P.expand r-family) r-family-normal
  r-family-forward = TypeMap.normalised-forward a b rC rR (Operator.Build.E.code rC rF rOutput) Cdom
    (Operator.Build.E.normal rC rF rOutput) Cdom-normal
    (Operator.Build.E.forward rC rF rOutput) Cdom-forward
  o-family-forward : R.Steps (P.expand o-family) o-family-normal
  o-family-forward = TypeMap.normalised-forward a b rC rO (Operator.Build.family rC rF rOutput) Cdom
    (Operator.Build.family-normal rC rF rOutput) Cdom-normal
    (Operator.Build.family-forward rC rF rOutput) Cdom-forward
  mapped-normal = R.rounds 4 (mapped-body a b
    (Operator.Build.normal rC rF rOutput) Cdom-normal)
  mapped-forward : R.Steps (P.expand mapped) mapped-normal
  mapped-forward = R.steps-trans
    (Map.Instance.forward a b zero rO (P.universe rC)
      (Operator.Build.family rC rF rOutput) (Operator.Build.code rC rF rOutput) Cdom)
    (R.steps-trans (type-map-forward a b {h = P.expand (Operator.Build.code rC rF rOutput)} {G = P.expand Cdom}
      {H = Operator.Build.normal rC rF rOutput} {V = Cdom-normal}
      (Operator.Build.forward rC rF rOutput) Cdom-forward)
      (R.rounds-sound 4 (mapped-body a b (Operator.Build.normal rC rF rOutput) Cdom-normal)))

  H-constant : P.Code zero
  H-constant = Constant.Instance.code a b zero (P.universe rH) H
  H-constant-typed : N.Typ N.empty (P.expand H-constant) (Map.input a b (R.U rH))
  H-constant-typed = Constant.Instance.typed a b zero (P.universe rH) H (N.universe rH) hH

  H-constant-normal : N.Term zero
  H-constant-normal = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b)) (At.subject (At.P5 rF rOutput)))
  H-constant-forward : R.Steps (P.expand H-constant) H-constant-normal
  H-constant-forward = Constant.Instance.forward a b zero (P.universe rH) H

  C₁-type C₁-family C₁-maker C₁ : P.Code zero
  C₁-type = P.arrow rH zero H (P.universe rR)
  C₁-family = P.constant zero zero (P.universe rR) (P.universe (suc rH)) C₁-type
  C₁-maker = P.apply (P.apply (P.atom (At.K1 zero rH)) (P.universe rR)) H
  C₁ = Map.Instance.code a b zero (suc rH) (P.universe rR) C₁-family C₁-maker r-family
  hC₁-type : N.Typ N.empty (P.expand C₁-type) (R.U (suc rH))
  hC₁-type = P.arrow-typed {D = H} {E = P.universe rR} rH zero hH (N.universe rR)
  hC₁-family = P.constant-typed {D = P.universe rR} {E = P.universe (suc rH)} {t = C₁-type}
    zero zero (N.universe rR) (N.universe (suc rH)) hC₁-type
  hC₁-maker = N.conversion (N.application
    (N.application (At.scheme-typed N.empty (At.K1 zero rH)) (N.universe rR)) hH)
    (Dep.family-sorted (N.universe rR) hC₁-family) (CD.beta-rounds 4 refl)
  C₁-typed : P.Typed N.empty C₁
  C₁-typed = _ , Map.Instance.typed a b zero (suc rH) (P.universe rR) C₁-family C₁-maker r-family
    (N.universe rR) hC₁-family hC₁-maker r-family-typed
  C₁-maker-normal : N.Term zero
  C₁-maker-normal = R.lam (R.U rR) (R.lam (At.subject (At.P5 rF rOutput)) (R.var (fsuc fzero)))
  C₁-maker-forward : R.Steps (P.expand C₁-maker) C₁-maker-normal
  C₁-maker-forward = R.rounds-sound 2 (P.expand C₁-maker)
  C₁-normal = R.rounds 4 (mapped-body a b C₁-maker-normal r-family-normal)
  C₁-forward : R.Steps (P.expand C₁) C₁-normal
  C₁-forward = R.steps-trans
    (Map.Instance.forward a b zero (suc rH) (P.universe rR) C₁-family C₁-maker r-family)
    (R.steps-trans (type-map-forward a b {h = P.expand C₁-maker} {G = P.expand r-family}
      {H = C₁-maker-normal} {V = r-family-normal} C₁-maker-forward r-family-forward)
      (R.rounds-sound 4 (mapped-body a b C₁-maker-normal r-family-normal)))

  Hc₁-value Hc₁ Hf₁ Hg₁ : P.Code zero
  Hc₁-value = Constant.Instance.code a b zero (P.universe (suc rH)) C₁-type
  Hc₁ = Fold.code a b (suc rH) Hc₁-value
  Hf₁ = Fold.code a b rO o-family
  Hg₁ = Fold.code a b rH H-constant
  Hc₁-value-typed : N.Typ N.empty (P.expand Hc₁-value) (Map.input a b (R.U (suc rH)))
  Hc₁-value-typed = Constant.Instance.typed a b zero (P.universe (suc rH)) C₁-type
    (N.universe (suc rH)) hC₁-type
  Hc₁-typed = Fold.typed a b (suc rH) Hc₁-value Hc₁-value-typed
  Hf₁-typed = Fold.typed a b rO o-family o-family-typed
  Hg₁-typed = Fold.typed a b rH H-constant H-constant-typed
  Hc₁-value-normal : N.Term zero
  Hc₁-value-normal = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
    (L.arrow (At.subject (At.P5 rF rOutput)) (R.U rR)))
  Hc₁-value-forward : R.Steps (P.expand Hc₁-value) Hc₁-value-normal
  Hc₁-value-forward = R.steps-trans
    (Constant.Instance.forward a b zero (P.universe (suc rH)) C₁-type)
    (R.steps-lam R.done (R.steps-lam R.done
      (Read.rename-steps fsuc (Read.rename-steps fsuc (P.arrow-forward rH zero H (P.universe rR))))))
  Hc₁-normal = Fold.target a b (suc rH) Hc₁-value Hc₁-value-normal
  Hf₁-normal = Fold.target a b rO o-family o-family-normal
  Hg₁-normal = Fold.target a b rH H-constant H-constant-normal
  Hc₁-forward : R.Steps (P.expand Hc₁) Hc₁-normal
  Hc₁-forward = Fold.forward a b (suc rH) Hc₁-value Hc₁-value-normal Hc₁-value-forward
  Hf₁-forward : R.Steps (P.expand Hf₁) Hf₁-normal
  Hf₁-forward = Fold.forward a b rO o-family o-family-normal o-family-forward
  Hg₁-forward : R.Steps (P.expand Hg₁) Hg₁-normal
  Hg₁-forward = Fold.forward a b rH H-constant H-constant-normal H-constant-forward

  C₁-classifier : N.Term zero
  C₁-classifier = Map.input a b (L.arrow (At.subject (At.P5 rF rOutput)) (R.U rR))
  C₁-precise : N.Typ N.empty (P.expand C₁) C₁-classifier
  C₁-precise = N.conversion (snd C₁-typed)
    (N.product (N.universe a) (N.product (L.arrow-sorted (N.lookup-var fzero) (N.universe b))
      (L.arrow-sorted (At.scheme-typed (N.extend (N.extend N.empty (R.U a)) (R.pi (R.var fzero) (R.U b))) (At.P5 rF rOutput)) (N.universe rR))))
    (CD.beta-rounds 8 refl)
  mapped-classifier-normal = R.rounds 4 (Map.output a b (Operator.Build.family-normal rC rF rOutput) Cdom-normal)
  mapped-classifier-forward : R.Steps
    (Map.output a b (P.expand (Operator.Build.family rC rF rOutput)) (P.expand Cdom)) mapped-classifier-normal
  mapped-classifier-forward = R.steps-trans
    (map-classifier-forward a b {h = P.expand (Operator.Build.family rC rF rOutput)} {G = P.expand Cdom}
      {H = Operator.Build.family-normal rC rF rOutput} {V = Cdom-normal}
      (Operator.Build.family-forward rC rF rOutput) Cdom-forward)
    (R.rounds-sound 4 (Map.output a b (Operator.Build.family-normal rC rF rOutput) Cdom-normal))

  second-sort : P.Code zero
  second-sort = Comp.Instance.Applied.program zero zero zero (P.universe rC) (P.universe rG)
    (P.universe (suc rG)) (P.atom (At.I6 rG rB)) (P.atom (At.I6 rC rF))
  second-sort-typed : N.Typ N.empty (P.expand second-sort) (L.arrow (R.U rC) (R.U (suc rG)))
  second-sort-typed = Comp.Instance.Applied.program-typed zero zero zero (P.universe rC) (P.universe rG)
    (P.universe (suc rG)) (P.atom (At.I6 rG rB)) (P.atom (At.I6 rC rF))
    (N.universe rC) (N.universe rG) (N.universe (suc rG))
    (At.scheme-typed N.empty (At.I6 rG rB)) (At.scheme-typed N.empty (At.I6 rC rF))
  second-sort-normal : N.Term zero
  second-sort-normal = R.lam (R.U rC) (R.pi (R.pi (R.var fzero) (R.U rF)) (R.U rB))
  second-sort-forward : R.Steps (P.expand second-sort) second-sort-normal
  second-sort-forward = R.steps-trans
    (Comp.Instance.Applied.program-forward zero zero zero (P.universe rC) (P.universe rG)
      (P.universe (suc rG)) (P.atom (At.I6 rG rB)) (P.atom (At.I6 rC rF)))
    (R.rounds-sound 4 _)
  second-function-typed : N.Typ N.empty (P.expand (P.atom (At.P10 rC rF rOutput)))
    (Dep.family (R.U rC) (P.expand second-sort))
  second-function-typed = family-convert {r = suc rG} {D = R.U rC} {F = P.expand second-sort}
    {t = P.expand (P.atom (At.P10 rC rF rOutput))}
    (N.universe rC) second-sort-typed (At.scheme-typed N.empty (At.P10 rC rF rOutput)) second-sort-forward
  C₂ : P.Code zero
  C₂ = Map.Instance.code a b zero (suc rG) (P.universe rC) second-sort (P.atom (At.P10 rC rF rOutput)) Cdom
  C₂-typed : P.Typed N.empty C₂
  C₂-typed = _ , Map.Instance.typed a b zero (suc rG) (P.universe rC) second-sort (P.atom (At.P10 rC rF rOutput)) Cdom
    (N.universe rC) second-sort-typed second-function-typed hCdom
  C₂-normal = R.rounds 4 (mapped-body a b (At.subject (At.P10 rC rF rOutput)) Cdom-normal)
  C₂-forward : R.Steps (P.expand C₂) C₂-normal
  C₂-forward = R.steps-trans
    (Map.Instance.forward a b zero (suc rG) (P.universe rC) second-sort (P.atom (At.P10 rC rF rOutput)) Cdom)
    (R.steps-trans (type-map-forward a b {h = P.expand (P.atom (At.P10 rC rF rOutput))} {G = P.expand Cdom}
      {H = At.subject (At.P10 rC rF rOutput)} {V = Cdom-normal}
      (R.done) Cdom-forward)
      (R.rounds-sound 4 (mapped-body a b (At.subject (At.P10 rC rF rOutput)) Cdom-normal)))
  C₂-classifier-normal = R.rounds 4 (Map.output a b second-sort-normal Cdom-normal)
  C₂-classifier-forward : R.Steps (Map.output a b (P.expand second-sort) (P.expand Cdom)) C₂-classifier-normal
  C₂-classifier-forward = R.steps-trans
    (map-classifier-forward a b {h = P.expand second-sort} {G = P.expand Cdom}
      {H = second-sort-normal} {V = Cdom-normal} second-sort-forward Cdom-forward)
    (R.rounds-sound 4 (Map.output a b second-sort-normal Cdom-normal))
  C₂-sort Hc₂ Hf₂ Hg₂ : P.Code zero
  C₂-sort = TypeMap.code a b rC (suc rG) second-sort Cdom
  Hc₂ = Fold.code a b (suc rG) C₂-sort
  Hf₂ = Fold.code a b rR r-family
  Hg₂ = Fold.code a b rG g-domain
  C₂-sort-typed = TypeMap.typed a b rC (suc rG) second-sort Cdom second-sort-typed hCdom
  Hc₂-typed = Fold.typed a b (suc rG) C₂-sort C₂-sort-typed
  Hf₂-typed = Fold.typed a b rR r-family r-family-typed
  Hg₂-typed = Fold.typed a b rG g-domain g-domain-typed
  C₂-sort-normal = R.rounds 4 (mapped-body a b second-sort-normal Cdom-normal)
  C₂-sort-forward : R.Steps (P.expand C₂-sort) C₂-sort-normal
  C₂-sort-forward = TypeMap.normalised-forward a b rC (suc rG) second-sort Cdom
    second-sort-normal Cdom-normal second-sort-forward Cdom-forward
  Hc₂-normal = Fold.target a b (suc rG) C₂-sort C₂-sort-normal
  Hf₂-normal = Fold.target a b rR r-family r-family-normal
  Hg₂-normal = Fold.target a b rG g-domain g-domain-normal
  Hc₂-forward : R.Steps (P.expand Hc₂) Hc₂-normal
  Hc₂-forward = Fold.forward a b (suc rG) C₂-sort C₂-sort-normal C₂-sort-forward
  Hf₂-forward : R.Steps (P.expand Hf₂) Hf₂-normal
  Hf₂-forward = Fold.forward a b rR r-family r-family-normal r-family-forward
  Hg₂-forward : R.Steps (P.expand Hg₂) Hg₂-normal
  Hg₂-forward = Fold.forward a b rG g-domain g-domain-normal g-domain-forward
