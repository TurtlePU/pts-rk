{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralSDependentMetadata where

-- A closed S-domain classifier family, built by dependent postcomposition.
open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralComposition as Comp
import NativeLiteralDependentComposition as Dep
import NativeLiteralPolymorphicDependentMap as Map
import NativeLiteralConstantDomain as CD
import NativeTyping as N
import NativeLeibniz as L
import BoundedReduction as R

module Build {n : Nat} (a b c r : Nat) where
  e = suc (suc b)
  module F = Comp.Instance.Applied {n = n} zero zero zero
    (P.universe b) (P.universe (suc b)) (P.universe e)
    (P.atom (At.I6 (suc b) zero)) (P.atom (At.I6 b c))
  module H = Dep.Instance {n = n} zero zero e
    (P.universe b) (P.universe (suc b)) (P.atom (At.I6 (suc b) zero))
    (P.atom (At.I7 (suc b) r)) (P.atom (At.I6 b c))
  module M = Map.Instance a b e F.program H.code
  code : P.Code n
  code = M.code
  normal : N.Term n
  normal = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
    (R.lam (R.var (fsuc fzero))
      (R.lam (R.pi (R.app (R.var (fsuc fzero)) (R.var fzero)) (R.U c)) (R.U r))))
  classifier : N.Term n
  classifier = R.pi (R.U a) (R.pi (R.pi (R.var fzero) (R.U b))
    (R.pi (R.var (fsuc fzero))
      (R.pi (R.pi (R.app (R.var (fsuc fzero)) (R.var fzero)) (R.U c)) (R.U zero))))
  normal-typed : (Γ : N.Context n) → N.Typ Γ normal classifier
  normal-typed Γ = N.abstraction (N.universe a)
    (N.abstraction (N.product (N.lookup-var fzero) (N.universe b))
      (N.abstraction (N.lookup-var (fsuc fzero))
        (N.abstraction (N.product (N.application (N.lookup-var (fsuc fzero)) (N.lookup-var fzero)) (N.universe c))
          (N.universe r))))
  forward : R.Steps (P.expand code) normal
  forward = R.steps-trans M.forward
    (R.steps-lam R.done (R.steps-lam R.done (R.steps-lam R.done
      (R.rounds-sound 16 (R.app (R.shift (R.shift (R.shift (P.expand H.code))))
        (R.app (R.var (fsuc fzero)) (R.var fzero)))))))
  typed : (Γ : N.Context n) → N.WellFormed Γ → N.Typ Γ (P.expand code) classifier
  typed Γ wf = P.retype-forward {t = code} wf (M.classifier , M.typed hF hH) (normal-typed Γ) forward
    where
    hF = F.program-typed (N.universe b) (N.universe (suc b)) (N.universe e)
      (At.scheme-typed Γ (At.I6 (suc b) zero)) (At.scheme-typed Γ (At.I6 b c))
    hRaw = H.typed (N.universe b) (N.universe (suc b)) (At.scheme-typed Γ (At.I6 (suc b) zero))
      (N.conversion (At.scheme-typed Γ (At.I7 (suc b) r))
        (Dep.family-sorted (N.universe (suc b)) (At.scheme-typed Γ (At.I6 (suc b) zero)))
        (CD.beta-rounds 2 refl)) (At.scheme-typed Γ (At.I6 b c))
    hH = N.conversion hRaw (Dep.family-sorted (N.universe b) hF) (CD.beta-rounds 16 refl)
