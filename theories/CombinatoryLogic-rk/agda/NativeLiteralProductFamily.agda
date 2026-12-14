{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralProductFamily where

-- Literal dependent product formation along a supplied family.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (subst2)
open import FiniteSyntax using (Fin; fzero; fsuc)
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralProgramSubstitution as Action
import NativeLiteralConstantDomain as CD
import NativeLiteralComposition as Comp
import NativeLiteralDependentComposition as Dep
import NativeLiteralVaryingFamily as Varying
import NativeTyping as N
import NativeAlgebra as A
import NativeLeibniz as L
import NativeSubstitution as Sub
import BoundedReduction as R

module Recipe {n : Nat} (a b c : Nat) (A B C : P.Code n) where
  r = max (suc b) c
  module Domain = Comp.Instance.Applied a zero zero A (P.universe b)
    (P.universe (suc b)) (P.atom (At.I6 b c)) B
  module Function = Dep.Instance a zero (suc (suc b)) A (P.universe b)
    (P.atom (At.P3 b c r)) (P.atom (At.P1 b c)) B
  sort = P.constant a zero A (P.universe zero) (P.universe r)
  module Classifier = Varying.Instance a (suc b) zero A Domain.program sort
  s = P.atom {n = n} (At.S1 a (suc b) zero zero)
  p1 = P.apply s A
  p2 = P.apply p1 Domain.program
  p3 = P.apply p2 Classifier.code
  p4 = P.apply p3 Function.code
  code = P.apply p4 C

module Template (a b c : Nat) where
  private
    Γ₁ = N.extend N.empty (R.U a)
    Γ₂ = N.extend Γ₁ (L.arrow (R.var fzero) (R.U b))
  Γ : N.Context 3
  Γ = N.extend Γ₂ (R.pi (R.var (fsuc fzero))
    (R.pi (R.app (R.var (fsuc fzero)) (R.var fzero)) (R.U c)))
  wf : N.WellFormed Γ
  wf = N.wf-extend (N.wf-extend (N.wf-extend N.wf-empty (N.universe a))
    (L.arrow-sorted (N.lookup-var fzero) (N.universe b)))
    (N.product (N.lookup-var (fsuc fzero))
      (N.product (N.application (N.lookup-var (fsuc fzero)) (N.lookup-var fzero)) (N.universe c)))
  A B C : P.Code 3
  A = P.free (fsuc (fsuc fzero))
  B = P.free (fsuc fzero)
  C = P.free fzero
  hA : N.Typ Γ (P.expand A) (R.U a)
  hA = N.lookup-var (fsuc (fsuc fzero))
  hB : N.Typ Γ (P.expand B) (L.arrow (P.expand A) (R.U b))
  hB = N.lookup-var (fsuc fzero)
  hC : N.Typ Γ (P.expand C) (R.pi (P.expand A)
    (R.pi (R.app (R.shift (P.expand B)) (R.var fzero)) (R.U c)))
  hC = N.lookup-var fzero
  module Q = Recipe a b c A B C
  domain-typed = Q.Domain.program-typed hA (N.universe b) (N.universe (suc b))
    (At.scheme-typed Γ (At.I6 b c)) hB
  function-typed = Q.Function.typed hA (N.universe b) (At.scheme-typed Γ (At.P3 b c Q.r))
    (N.conversion (At.scheme-typed Γ (At.P1 b c))
      (Dep.family-sorted (N.universe b) (At.scheme-typed Γ (At.P3 b c Q.r))) (CD.beta-rounds 2 refl)) hB
  sort-typed = P.constant-typed {D = A} {E = P.universe zero} {t = P.universe Q.r}
    a zero hA (N.universe zero) (N.universe Q.r)
  classifier-typed = Q.Classifier.typed hA domain-typed sort-typed
  typed : P.Typed Γ Q.code
  typed = h5
    where
    h0 : P.Typed Γ Q.s
    h0 = At.classifier (At.S1 a (suc b) zero zero) , At.scheme-typed Γ (At.S1 a (suc b) zero zero)
    h1 : P.Typed Γ Q.p1
    h1 = P.apply-forward {f = Q.s} {x = A} wf h0 hA R.done N.beta-refl
    h2 : P.Typed Γ Q.p2
    h2 = P.apply-forward {f = Q.p1} {x = Q.Domain.program} wf h1 domain-typed
      (R.rounds-sound 2 (P.expand Q.p1)) (CD.beta-rounds 8 refl)
    h3 : P.Typed Γ Q.p3
    h3 = P.apply-forward {f = Q.p2} {x = Q.Classifier.code} wf h2 classifier-typed
      (R.rounds-sound 8 (P.expand Q.p2)) (CD.beta-rounds 12 refl)
    h4 : P.Typed Γ Q.p4
    h4 = P.apply-forward {f = Q.p3} {x = Q.Function.code} wf h3 function-typed
      (R.rounds-sound 16 (P.expand Q.p3)) (CD.beta-rounds 16 refl)
    h5 : P.Typed Γ Q.code
    h5 = P.apply-forward {f = Q.p4} {x = C} wf h4 hC
      (R.rounds-sound 16 (P.expand Q.p4)) (CD.beta-rounds 16 refl)
  normal : N.Term 3
  normal = R.lam (P.expand A) (R.pi (R.app (R.shift (P.expand B)) (R.var fzero))
    (R.app (R.app (R.shift (R.shift (P.expand C))) (R.var (fsuc fzero))) (R.var fzero)))
  classifier : N.Term 3
  classifier = L.arrow (P.expand A) (R.U Q.r)
  normal-typed : N.Typ Γ normal classifier
  normal-typed = N.abstraction hA
    (N.product (N.application (N.lookup-var (fsuc (fsuc fzero))) (N.lookup-var fzero))
      (N.application (N.application (N.lookup-var (fsuc (fsuc fzero))) (N.lookup-var (fsuc fzero)))
        (N.lookup-var fzero)))
  forward : R.Steps (P.expand Q.code) normal
  forward = R.rounds-sound 16 (P.expand Q.code)
  precisely-typed : N.Typ Γ (P.expand Q.code) classifier
  precisely-typed = P.retype-forward {t = Q.code} wf typed normal-typed forward

module Instance {n : Nat} (a b c : Nat) (A B C : P.Code n) where
  module T = Template a b c
  module Q = Recipe a b c A B C
  code : P.Code n
  code = Q.code
  images : Fin 3 → P.Code n
  images i = R.caseFin i C (λ j → R.caseFin j B (λ k → R.caseFin k A (λ ())))
  σ : Fin 3 → N.Term n
  σ i = P.expand (images i)
  classifier : N.Term n
  classifier = L.arrow (P.expand A) (R.U Q.r)
  typed : {Γ : N.Context n} → N.Typ Γ (P.expand A) (R.U a)
    → N.Typ Γ (P.expand B) (L.arrow (P.expand A) (R.U b))
    → N.Typ Γ (P.expand C) (R.pi (P.expand A)
      (R.pi (R.app (R.shift (P.expand B)) (R.var fzero)) (R.U c)))
    → N.Typ Γ (P.expand code) classifier
  typed {Γ} hA hB hC = Action.typed images valid {t = T.Q.code} T.precisely-typed
    where
    valid : Sub.TypedSub T.Γ Γ σ
    valid i = A.fin-cases (λ i → N.Typ Γ (σ i) (R.replace σ (N.lookup T.Γ i))) i hC
      (λ j → A.fin-cases (λ j → N.Typ Γ (σ (fsuc j)) (R.replace σ (N.lookup T.Γ (fsuc j)))) j
        (subst (N.Typ Γ (P.expand B)) (sym (L.arrow-replace σ (P.expand T.A) (R.U b))) hB)
        (λ k → A.fin-cases (λ k → N.Typ Γ (σ (fsuc (fsuc k)))
          (R.replace σ (N.lookup T.Γ (fsuc (fsuc k))))) k hA (λ ())))
  normal : N.Term n
  normal = R.lam (P.expand A) (R.pi (R.app (R.shift (P.expand B)) (R.var fzero))
    (R.app (R.app (R.shift (R.shift (P.expand C))) (R.var (fsuc fzero))) (R.var fzero)))
  forward : R.Steps (P.expand code) normal
  forward = subst2 R.Steps (Action.expand-replace images T.Q.code) refl (Action.steps σ T.forward)
