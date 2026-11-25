{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralSCompositionSort where

open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralSSecondDomain as Domain
import NativeLiteralSProductFirstTable as Table
import NativeLiteralSProductMetadata as Meta
import NativeLiteralDoubleMap as Map
import NativeLiteralConstantDomain as CD
import NativeLiteralDependentComposition as Dep
import NativeAlgebra as A
import NativeTyping as N
import NativeSubstitution as Sub
import NativePreservation as Pres
import NativeLeibniz as L
import DependentCombinatoryReadback as Read
import BoundedReduction as R

family-weaken : ∀ {n} {Γ : N.Context n} {V D F h : N.Term n}
  → N.Typ Γ h (Dep.family D F)
  → N.Typ (N.extend Γ V) (R.shift h) (Dep.family (R.shift D) (R.shift F))
family-weaken {Γ = Γ} {V} {D} {F} {h} hh = subst (N.Typ (N.extend Γ V) (R.shift h))
  (cong (R.pi (R.shift D)) (cong₂ R.app (A.rename-shift fsuc F) refl))
  (Sub.weakening hh)
family-apply : ∀ {n} {Γ : N.Context n} {D F h x : N.Term n}
  → N.Typ Γ h (Dep.family D F) → N.Typ Γ x D → N.Typ Γ (R.app h x) (R.app F x)
family-apply {Γ = Γ} {F = F} {h} {x} hh hx = subst (N.Typ Γ (R.app h x))
  (cong₂ R.app (A.substitute-shift F x) refl) (N.application hh hx)

module General (a b k d : Nat) (r : Nat)
  (G : P.Code zero) (source : N.Term zero)
  (hG : N.Typ N.empty (P.expand G) (Meta.sort₂ a b k))
  (source-forward : R.Steps (P.expand G) source) where
  q = suc (suc k)
  D F h : P.Code zero
  D = P.universe k
  F = P.atom (At.P3 k d zero)
  h = P.atom (At.P8 k d r)
  module Q where
    code = Map.Instance.code a b zero q D F h G
    typed = Map.Instance.typed a b zero q D F h G
    normal = Map.Instance.normal a b zero q D F h G
    forward = Map.Instance.forward a b zero q D F h G
  head-sorted : N.Typ N.empty (P.expand F) (L.arrow (R.U k) (R.U q))
  head-sorted = At.scheme-typed N.empty (At.P3 k d zero)
  head-typed : N.Typ N.empty (P.expand h) (Dep.family (R.U k) (P.expand F))
  head-typed = N.conversion (At.scheme-typed N.empty (At.P8 k d r))
    (Dep.family-sorted (N.universe k) head-sorted) (CD.beta-rounds 2 refl)
  preliminary = Q.typed (N.universe k) head-sorted head-typed hG
  source-typed = Pres.subject-reductions N.wf-empty hG source-forward
  code = Q.code
  normal : N.Term zero
  normal = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
    (R.app (R.shift (R.shift (P.expand h)))
      (R.app (R.app (R.shift (R.shift source)) (R.var (fsuc fzero))) (R.var fzero))))
  classifier = Map.output a b (P.expand F) source
  normal-typed : N.Typ N.empty normal classifier
  normal-typed = N.abstraction (N.universe a)
    (N.abstraction (N.product (N.lookup-var fzero) (N.universe b))
      (family-apply {D = R.U k} {F = R.shift (R.shift (P.expand F))}
        (family-weaken {D = R.U k} {F = R.shift (P.expand F)}
          (family-weaken {D = R.U k} {F = P.expand F} head-typed))
        (N.application (N.application (Sub.weakening (Sub.weakening source-typed))
          (N.lookup-var (fsuc fzero))) (N.lookup-var fzero))))
  forward : R.Steps (P.expand code) normal
  forward = R.steps-trans Q.forward
    (R.steps-lam R.done (R.steps-lam R.done
      (R.steps-app R.done (R.steps-app (R.steps-app
        (Read.rename-steps fsuc (Read.rename-steps fsuc source-forward)) R.done) R.done))))
  typed : N.Typ N.empty (P.expand code) classifier
  typed = P.retype-forward {t = code} N.wf-empty (_ , preliminary) normal-typed forward

module Build (a b c : Nat) (r : Nat) where
  k = max (suc a) (suc b)
  G = Domain.Build.code a b c
  hG : N.Typ N.empty (P.expand G) (Meta.sort₂ a b k)
  hG = N.conversion (Domain.Build.precise a b c) (Meta.sort₂-typed a b k) (CD.beta-rounds 2 refl)
  source : N.Term zero
  source = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
    (R.pi (R.var (fsuc fzero)) (R.pi (R.app (R.var (fsuc fzero)) (R.var fzero)) (R.U c))))
  source-forward : R.Steps (P.expand G) source
  source-forward = Domain.Build.forward a b c
  code = General.code a b k (suc a) r G source hG source-forward
  typed = General.typed a b k (suc a) r G source hG source-forward
  classifier = General.classifier a b k (suc a) r G source hG source-forward
  normal = General.normal a b k (suc a) r G source hG source-forward
  forward = General.forward a b k (suc a) r G source hG source-forward
