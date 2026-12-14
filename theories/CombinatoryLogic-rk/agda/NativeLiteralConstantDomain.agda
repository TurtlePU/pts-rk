{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralConstantDomain where

-- A fixed literal P4/K17/K1/S1 program. Finite reductions below operate
-- only on this known prefix; arbitrary supplied type programs are untouched.
open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeTyping as N
import NativeAlgebra as A
import NativeLeibniz as L
import NativeConfluence as Conf
import BoundedReduction as R
private variable n : Nat

beta-rounds : (k : Nat) {T V : N.Term n}
  → R.rounds k T ≡ R.rounds k V → N.Beta T V
beta-rounds k {T} {V} p = N.beta-trans (Conf.steps-beta (R.rounds-sound k T))
  (N.beta-trans (subst (N.Beta (R.rounds k T)) p N.beta-refl)
    (N.beta-sym (Conf.steps-beta (R.rounds-sound k V))))

module Prefix (d e : Nat) where
  s : P.Code n
  s = P.atom (At.S1 zero zero (suc d) zero)
  p1 : P.Code n
  p1 = P.apply s (P.universe d)
  p2 : P.Code n
  p2 = P.apply p1 (P.atom (At.P4 d e))
  p3 : P.Code n
  p3 = P.apply p2 (P.atom (At.K17 d e e))
  p4 : P.Code n
  p4 = P.apply p3 (P.apply (P.atom (At.K1 zero d)) (P.universe e))

  typed : (Γ : N.Context n) → N.WellFormed Γ → P.Typed Γ p4
  typed Γ wf = h4
    where
    h0 : P.Typed Γ s
    h0 = At.classifier (At.S1 zero zero (suc d) zero) , At.scheme-typed Γ (At.S1 zero zero (suc d) zero)
    h1 : P.Typed Γ p1
    h1 = P.apply-forward {f = s} {x = P.universe d} wf h0 (N.universe d) R.done N.beta-refl
    h2 : P.Typed Γ p2
    h2 = P.apply-forward {f = p1} {x = P.atom (At.P4 d e)} wf h1
      (At.scheme-typed Γ (At.P4 d e)) (R.rounds-sound 2 (P.expand p1)) (beta-rounds 2 refl)
    h3 : P.Typed Γ p3
    h3 = P.apply-forward {f = p2} {x = P.atom (At.K17 d e e)} wf h2
      (At.scheme-typed Γ (At.K17 d e e)) (R.rounds-sound 4 (P.expand p2)) (beta-rounds 2 refl)
    h4 : P.Typed Γ p4
    h4 = P.apply-forward {f = p3} {x = P.apply (P.atom (At.K1 zero d)) (P.universe e)} wf h3
      (N.application (At.scheme-typed Γ (At.K1 zero d)) (N.universe e))
      (R.rounds-sound 4 (P.expand p3)) (beta-rounds 2 refl)

  normal : N.Term n
  normal = R.lam (R.pi (R.U d) (R.U e))
    (R.lam (R.U d) (R.lam (R.var fzero)
      (R.app (R.var (fsuc (fsuc fzero))) (R.var (fsuc fzero)))))
  forward : R.Steps (P.expand (p4 {n})) normal
  forward = R.rounds-sound 4 (P.expand p4)

  classifier : N.Term n
  classifier = L.arrow (R.pi (R.U d) (R.U e)) (R.pi (R.U d) (R.pi (R.var fzero) (R.U e)))
  normal-typed : (Γ : N.Context n) → N.Typ Γ normal classifier
  normal-typed Γ = N.abstraction (N.product (N.universe d) (N.universe e))
    (N.abstraction (N.universe d) (N.abstraction (N.lookup-var fzero)
      (N.application (N.lookup-var (fsuc (fsuc fzero))) (N.lookup-var (fsuc fzero)))))
  precisely-typed : (Γ : N.Context n) → N.WellFormed Γ → N.Typ Γ (P.expand p4) classifier
  precisely-typed Γ wf = P.retype-forward {t = p4} wf (typed Γ wf) (normal-typed Γ) forward

program : (d e : Nat) → P.Code n → P.Code n
program d e D = P.apply (Prefix.p4 d e)
  (P.constant zero zero (P.universe d) (P.universe e) D)

program-type : (d e : Nat) → N.Term n
program-type d e = R.pi (R.U d) (R.pi (R.var fzero) (R.U e))

program-typed : {Γ : N.Context n} {D : P.Code n} (d e : Nat)
  → N.WellFormed Γ → N.Typ Γ (P.expand D) (R.U e)
  → N.Typ Γ (P.expand (program d e D)) (program-type d e)
program-typed {Γ = Γ} {D} d e wf hD = L.arrow-apply (Prefix.precisely-typed d e Γ wf)
  (P.constant-typed {D = P.universe d} {E = P.universe e} {t = D}
    zero zero (N.universe d) (N.universe e) hD)

result : (d : Nat) → N.Term n → N.Term n
result d D = R.lam (R.U d) (R.lam (R.var fzero) (R.shift (R.shift D)))

program-forward : (d e : Nat) (D : P.Code n)
  → R.Steps (P.expand (program d e D)) (result d (P.expand D))
program-forward d e D = R.steps-trans
  (R.steps-app (Prefix.forward d e) (P.constant-forward zero zero (P.universe d) (P.universe e) D))
  (subst (R.Steps _)
    (cong (λ t → R.lam (R.U d) (R.lam (R.var fzero) t)) body-path)
    (R.next R.beta (R.next (R.lam-right (R.lam-right R.beta)) R.done)))
  where
  body-path : R.substitute
    (R.rename (R.liftRenaming fsuc) (R.rename (R.liftRenaming fsuc) (R.shift (P.expand D))))
    (R.var (fsuc fzero)) ≡ R.shift (R.shift (P.expand D))
  body-path = cong (λ t → R.substitute t (R.var (fsuc fzero)))
    (cong (R.rename (R.liftRenaming fsuc)) (A.rename-shift fsuc (P.expand D))
      ∙ A.rename-shift fsuc (R.shift (P.expand D)))
    ∙ A.substitute-shift (R.shift (R.shift (P.expand D))) (R.var (fsuc fzero))
