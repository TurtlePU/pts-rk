{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralProductOperator where

-- The actual product-family prefix, before its family argument is supplied.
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

import NativeLiteralProductFamily as Family

module Template (a b c : Nat) where
  Γ : N.Context 2
  Γ = N.extend (N.extend N.empty (R.U a)) (L.arrow (R.var fzero) (R.U b))
  wf : N.WellFormed Γ
  wf = N.wf-extend (N.wf-extend N.wf-empty (N.universe a))
    (L.arrow-sorted (N.lookup-var fzero) (N.universe b))
  A B : P.Code 2
  A = P.free (fsuc fzero)
  B = P.free fzero
  hA : N.Typ Γ (P.expand A) (R.U a)
  hA = N.lookup-var (fsuc fzero)
  hB : N.Typ Γ (P.expand B) (L.arrow (P.expand A) (R.U b))
  hB = N.lookup-var fzero
  -- The final argument is absent from p4; the dummy universe is never used.
  module Q = Family.Recipe a b c A B (P.universe zero)
  code = Q.p4
  domain-typed = Q.Domain.program-typed hA (N.universe b) (N.universe (suc b))
    (At.scheme-typed Γ (At.I6 b c)) hB
  function-typed = Q.Function.typed hA (N.universe b) (At.scheme-typed Γ (At.P3 b c Q.r))
    (N.conversion (At.scheme-typed Γ (At.P1 b c))
      (Dep.family-sorted (N.universe b) (At.scheme-typed Γ (At.P3 b c Q.r))) (CD.beta-rounds 2 refl)) hB
  sort-typed = P.constant-typed {D = A} {E = P.universe zero} {t = P.universe Q.r}
    a zero hA (N.universe zero) (N.universe Q.r)
  classifier-typed = Q.Classifier.typed hA domain-typed sort-typed
  typed : P.Typed Γ code
  typed = h4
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
  input : N.Term 2
  input = R.pi (P.expand A) (R.pi (R.app (R.shift (P.expand B)) (R.var fzero)) (R.U c))
  output : N.Term 2
  output = L.arrow (P.expand A) (R.U Q.r)
  classifier = L.arrow input output
  input-typed : N.Typ Γ input (R.U (max (suc a) (suc b)))
  input-typed = N.product hA
    (N.product (N.application (N.lookup-var (fsuc fzero)) (N.lookup-var fzero)) (N.universe c))
  normal : N.Term 2
  normal = R.lam input (Family.Template.normal a b c)
  normal-typed : N.Typ Γ normal classifier
  normal-typed = N.abstraction input-typed (Family.Template.normal-typed a b c)
  forward : R.Steps (P.expand code) normal
  forward = R.rounds-sound 16 (P.expand code)
  precisely-typed : N.Typ Γ (P.expand code) classifier
  precisely-typed = P.retype-forward {t = code} wf typed normal-typed forward

module Instance {n : Nat} (a b c : Nat) (A B : P.Code n) where
  module T = Template a b c
  module Q = Family.Recipe a b c A B (P.universe zero)
  code : P.Code n
  code = Q.p4
  images : Fin 2 → P.Code n
  images i = R.caseFin i B (λ j → R.caseFin j A (λ ()))
  σ : Fin 2 → N.Term n
  σ i = P.expand (images i)
  input : N.Term n
  input = R.pi (P.expand A) (R.pi (R.app (R.shift (P.expand B)) (R.var fzero)) (R.U c))
  output : N.Term n
  output = L.arrow (P.expand A) (R.U Q.r)
  classifier = L.arrow input output
  typed : {Γ : N.Context n} → N.Typ Γ (P.expand A) (R.U a)
    → N.Typ Γ (P.expand B) (L.arrow (P.expand A) (R.U b))
    → N.Typ Γ (P.expand code) classifier
  typed {Γ} hA hB = subst (N.Typ Γ (P.expand code))
    (L.arrow-replace σ T.input T.output)
    (Action.typed images valid {t = T.code} T.precisely-typed)
    where
    valid : Sub.TypedSub T.Γ Γ σ
    valid i = A.fin-cases (λ i → N.Typ Γ (σ i) (R.replace σ (N.lookup T.Γ i))) i
      (subst (N.Typ Γ (P.expand B)) (sym (L.arrow-replace σ (P.expand T.A) (R.U b))) hB)
      (λ j → A.fin-cases (λ j → N.Typ Γ (σ (fsuc j)) (R.replace σ (N.lookup T.Γ (fsuc j)))) j hA (λ ()))
  normal : N.Term n
  normal = R.lam input (R.lam (R.shift (P.expand A))
    (R.pi (R.app (R.shift (R.shift (P.expand B))) (R.var fzero))
      (R.app (R.app (R.var (fsuc (fsuc fzero))) (R.var (fsuc fzero))) (R.var fzero))))
  forward : R.Steps (P.expand code) normal
  forward = subst2 R.Steps (Action.expand-replace images T.code) refl (Action.steps σ T.forward)
