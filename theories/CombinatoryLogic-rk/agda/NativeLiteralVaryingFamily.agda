{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralVaryingFamily where

-- Construct λx:A.λy:B x.E x from the two supplied type families.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (subst2)
open import FiniteSyntax using (Fin; fzero; fsuc)
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralProgramSubstitution as Action
import NativeLiteralConstantDomain as CD
import NativeLiteralComposition as Comp
import NativeLiteralDependentComposition as Dep
import NativeTyping as N
import NativeAlgebra as A
import NativeLeibniz as L
import NativeSubstitution as Sub
import BoundedReduction as R

module Recipe {n : Nat} (a b e : Nat) (A B E : P.Code n) where
  F : P.Code n
  F = P.atom {n = n} (At.K16 b e e)
  k : P.Code n
  k = P.apply (P.atom (At.K1 zero b)) (P.universe e)
  module Function = Dep.Instance a zero (suc b) A (P.universe b) F k B
  module Product = Comp.Instance.Applied a zero zero A (P.universe b)
    (P.universe (suc b)) (P.atom (At.I6 b e)) B
  kk : P.Code n
  kk = P.apply (P.apply (P.atom (At.K1 zero zero)) (P.universe (suc b))) (P.universe e)
  module Classifier = Comp.Instance.Applied a zero 1 A (P.universe (suc b))
    (P.atom (At.P5 e (suc b))) kk Product.program
  domain = P.constant a zero A (P.universe zero) (P.universe e)
  s = P.atom {n = n} (At.S1 a zero (suc b) zero)
  p1 = P.apply s A
  p2 = P.apply p1 domain
  p3 = P.apply p2 Classifier.program
  p4 = P.apply p3 Function.code
  code = P.apply p4 E

module Template (a b e : Nat) where
  private
    Γ₁ = N.extend N.empty (R.U a)
    Γ₂ = N.extend Γ₁ (L.arrow (R.var fzero) (R.U b))
  Γ : N.Context 3
  Γ = N.extend Γ₂ (L.arrow (R.var (fsuc fzero)) (R.U e))
  wf : N.WellFormed Γ
  wf = N.wf-extend (N.wf-extend (N.wf-extend N.wf-empty (N.universe a))
    (L.arrow-sorted (N.lookup-var fzero) (N.universe b)))
    (L.arrow-sorted (N.lookup-var (fsuc fzero)) (N.universe e))
  A B E : P.Code 3
  A = P.free (fsuc (fsuc fzero))
  B = P.free (fsuc fzero)
  E = P.free fzero
  hA : N.Typ Γ (P.expand A) (R.U a)
  hA = N.lookup-var (fsuc (fsuc fzero))
  hB : N.Typ Γ (P.expand B) (L.arrow (P.expand A) (R.U b))
  hB = N.lookup-var (fsuc fzero)
  hE : N.Typ Γ (P.expand E) (L.arrow (P.expand A) (R.U e))
  hE = N.lookup-var fzero
  module T = Recipe a b e A B E
  function-typed : N.Typ Γ (P.expand T.Function.code) T.Function.classifier
  function-typed = T.Function.typed hA (N.universe b) (At.scheme-typed Γ (At.K16 b e e))
    (N.conversion (N.application (At.scheme-typed Γ (At.K1 zero b)) (N.universe e))
      (Dep.family-sorted (N.universe b) (At.scheme-typed Γ (At.K16 b e e))) (CD.beta-rounds 2 refl)) hB
  product-typed = T.Product.program-typed hA (N.universe b) (N.universe (suc b))
    (At.scheme-typed Γ (At.I6 b e)) hB
  classifier-typed = T.Classifier.program-typed hA (N.universe (suc b))
    (At.scheme-typed Γ (At.P5 e (suc b)))
    (N.application (N.application (At.scheme-typed Γ (At.K1 zero zero)) (N.universe (suc b))) (N.universe e))
    product-typed
  domain-typed = P.constant-typed {D = A} {E = P.universe zero} {t = P.universe e}
    a zero hA (N.universe zero) (N.universe e)
  typed : P.Typed Γ T.code
  typed = h5
    where
    h0 : P.Typed Γ T.s
    h0 = At.classifier (At.S1 a zero (suc b) zero) , At.scheme-typed Γ (At.S1 a zero (suc b) zero)
    h1 : P.Typed Γ T.p1
    h1 = P.apply-forward {f = T.s} {x = A} wf h0 hA R.done N.beta-refl
    h2 : P.Typed Γ T.p2
    h2 = P.apply-forward {f = T.p1} {x = T.domain} wf h1 domain-typed
      (R.rounds-sound 2 (P.expand T.p1)) (CD.beta-rounds 4 refl)
    h3 : P.Typed Γ T.p3
    h3 = P.apply-forward {f = T.p2} {x = T.Classifier.program} wf h2 classifier-typed
      (R.rounds-sound 4 (P.expand T.p2)) (CD.beta-rounds 4 refl)
    h4 : P.Typed Γ T.p4
    h4 = P.apply-forward {f = T.p3} {x = T.Function.code} wf h3 function-typed
      (R.rounds-sound 8 (P.expand T.p3)) (CD.beta-rounds 8 refl)
    h5 : P.Typed Γ T.code
    h5 = P.apply-forward {f = T.p4} {x = E} wf h4 hE
      (R.rounds-sound 8 (P.expand T.p4)) (CD.beta-rounds 8 refl)
  normal : N.Term 3
  normal = R.lam (P.expand A) (R.lam (R.app (R.var (fsuc (fsuc fzero))) (R.var fzero))
    (R.app (R.var (fsuc (fsuc fzero))) (R.var (fsuc fzero))))
  classifier : N.Term 3
  classifier = R.pi (P.expand A) (R.pi (R.app (R.var (fsuc (fsuc fzero))) (R.var fzero)) (R.U e))
  normal-typed : N.Typ Γ normal classifier
  normal-typed = N.abstraction hA (N.abstraction
    (N.application (N.lookup-var (fsuc (fsuc fzero))) (N.lookup-var fzero))
    (N.application (N.lookup-var (fsuc (fsuc fzero))) (N.lookup-var (fsuc fzero))))
  forward : R.Steps (P.expand T.code) normal
  forward = R.rounds-sound 8 (P.expand T.code)
  precisely-typed : N.Typ Γ (P.expand T.code) classifier
  precisely-typed = P.retype-forward {t = T.code} wf typed normal-typed forward

module Instance {n : Nat} (a b e : Nat) (A B E : P.Code n) where
  module T = Template a b e
  module C = Recipe a b e A B E
  code : P.Code n
  code = C.code
  images : Fin 3 → P.Code n
  images i = R.caseFin i E (λ j → R.caseFin j B (λ k → R.caseFin k A (λ ())))
  σ : Fin 3 → N.Term n
  σ i = P.expand (images i)
  classifier : N.Term n
  classifier = R.pi (P.expand A) (R.pi (R.app (R.shift (P.expand B)) (R.var fzero)) (R.U e))
  typed : {Γ : N.Context n} → N.Typ Γ (P.expand A) (R.U a)
    → N.Typ Γ (P.expand B) (L.arrow (P.expand A) (R.U b))
    → N.Typ Γ (P.expand E) (L.arrow (P.expand A) (R.U e))
    → N.Typ Γ (P.expand code) classifier
  typed {Γ} hA hB hE = Action.typed images valid {t = T.T.code} T.precisely-typed
    where
    valid : Sub.TypedSub T.Γ Γ σ
    valid i = A.fin-cases (λ i → N.Typ Γ (σ i) (R.replace σ (N.lookup T.Γ i))) i
      (subst (N.Typ Γ (P.expand E)) (sym (L.arrow-replace σ (P.expand T.A) (R.U e))) hE)
      (λ j → A.fin-cases (λ j → N.Typ Γ (σ (fsuc j)) (R.replace σ (N.lookup T.Γ (fsuc j)))) j
        (subst (N.Typ Γ (P.expand B)) (sym (L.arrow-replace σ (P.expand T.A) (R.U b))) hB)
        (λ k → A.fin-cases (λ k → N.Typ Γ (σ (fsuc (fsuc k)))
          (R.replace σ (N.lookup T.Γ (fsuc (fsuc k))))) k hA (λ ())))
  normal : N.Term n
  normal = R.lam (P.expand A) (R.lam (R.app (R.shift (P.expand B)) (R.var fzero))
    (R.app (R.shift (R.shift (P.expand E))) (R.var (fsuc fzero))))
  forward : R.Steps (P.expand code) normal
  forward = subst2 R.Steps (Action.expand-replace images T.T.code) refl (Action.steps σ T.forward)
