{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralPolymorphicConstant where

-- Literal program for λA:Ua.λx:A.t, with t:Z supplied independently.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (subst2)
open import FiniteSyntax using (Fin; fzero; fsuc)
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralProgramSubstitution as Action
import NativeLiteralConstantDomain as CD
import NativeLiteralArrow as Arrow
import NativeLiteralVaryingFamily as Varying
import NativeTyping as N
import NativeAlgebra as A
import NativeLeibniz as L
import NativeSubstitution as Sub
import BoundedReduction as R

module Recipe {n : Nat} (a e : Nat) (Z t : P.Code n) where
  r = max (suc a) e
  domain : P.Code n
  domain = P.universe a
  B = P.constant zero zero domain (P.universe e) Z
  F = P.apply (Arrow.CodomainFirst.code a e) Z
  module C = Varying.Instance zero e r domain B F
  f = P.apply (P.atom (At.K1 e a)) Z
  g = P.constant zero e domain Z t
  s = P.atom {n = n} (At.S1 zero e r zero)
  p1 = P.apply s domain
  p2 = P.apply p1 B
  p3 = P.apply p2 C.code
  p4 = P.apply p3 f
  code = P.apply p4 g

module Template (a e : Nat) where
  Γ : N.Context 2
  Γ = N.extend (N.extend N.empty (R.U e)) (R.var fzero)
  wf : N.WellFormed Γ
  wf = N.wf-extend (N.wf-extend N.wf-empty (N.universe e)) (N.lookup-var fzero)
  Z t : P.Code 2
  Z = P.free (fsuc fzero)
  t = P.free fzero
  hZ : N.Typ Γ (P.expand Z) (R.U e)
  hZ = N.lookup-var (fsuc fzero)
  ht : N.Typ Γ (P.expand t) (P.expand Z)
  ht = N.lookup-var fzero
  module Q = Recipe a e Z t
  hB = P.constant-typed {D = Q.domain} {E = P.universe e} {t = Z}
    zero zero (N.universe a) (N.universe e) hZ
  hF = N.application (Arrow.CodomainFirst.typed a e Γ wf) hZ
  hC = Q.C.typed (N.universe a) hB hF
  hf = N.application (At.scheme-typed Γ (At.K1 e a)) hZ
  hg = P.constant-typed {D = Q.domain} {E = Z} {t = t} zero e (N.universe a) hZ ht
  typed : P.Typed Γ Q.code
  typed = h5
    where
    h0 : P.Typed Γ Q.s
    h0 = At.classifier (At.S1 zero e Q.r zero) , At.scheme-typed Γ (At.S1 zero e Q.r zero)
    h1 : P.Typed Γ Q.p1
    h1 = P.apply-forward {f = Q.s} {x = Q.domain} wf h0 (N.universe a) R.done N.beta-refl
    h2 : P.Typed Γ Q.p2
    h2 = P.apply-forward {f = Q.p1} {x = Q.B} wf h1 hB
      (R.rounds-sound 2 (P.expand Q.p1)) (CD.beta-rounds 8 refl)
    h3 : P.Typed Γ Q.p3
    h3 = P.apply-forward {f = Q.p2} {x = Q.C.code} wf h2 hC
      (R.rounds-sound 4 (P.expand Q.p2)) (CD.beta-rounds 12 refl)
    h4 : P.Typed Γ Q.p4
    h4 = P.apply-forward {f = Q.p3} {x = Q.f} wf h3 hf
      (R.rounds-sound 16 (P.expand Q.p3)) (CD.beta-rounds 16 refl)
    h5 : P.Typed Γ Q.code
    h5 = P.apply-forward {f = Q.p4} {x = Q.g} wf h4 hg
      (R.rounds-sound 16 (P.expand Q.p4)) (CD.beta-rounds 16 refl)
  normal : N.Term 2
  normal = R.lam (R.U a) (R.lam (R.var fzero) (R.var (fsuc (fsuc fzero))))
  classifier : N.Term 2
  classifier = R.pi (R.U a) (R.pi (R.var fzero) (R.var (fsuc (fsuc (fsuc fzero)))))
  normal-typed : N.Typ Γ normal classifier
  normal-typed = N.abstraction (N.universe a) (N.abstraction (N.lookup-var fzero)
    (N.lookup-var (fsuc (fsuc fzero))))
  forward : R.Steps (P.expand Q.code) normal
  forward = R.rounds-sound 16 (P.expand Q.code)
  precisely-typed : N.Typ Γ (P.expand Q.code) classifier
  precisely-typed = P.retype-forward {t = Q.code} wf typed normal-typed forward

module Instance {n : Nat} (a e : Nat) (Z t : P.Code n) where
  module T = Template a e
  module Q = Recipe a e Z t
  code : P.Code n
  code = Q.code
  images : Fin 2 → P.Code n
  images i = R.caseFin i t (λ j → R.caseFin j Z (λ ()))
  σ : Fin 2 → N.Term n
  σ i = P.expand (images i)
  classifier : N.Term n
  classifier = R.pi (R.U a) (R.pi (R.var fzero) (R.shift (R.shift (P.expand Z))))
  typed : {Γ : N.Context n} → N.Typ Γ (P.expand Z) (R.U e)
    → N.Typ Γ (P.expand t) (P.expand Z) → N.Typ Γ (P.expand code) classifier
  typed {Γ} hZ ht = Action.typed images valid {t = T.Q.code} T.precisely-typed
    where
    valid : Sub.TypedSub T.Γ Γ σ
    valid i = A.fin-cases (λ i → N.Typ Γ (σ i) (R.replace σ (N.lookup T.Γ i))) i ht
      (λ j → A.fin-cases (λ j → N.Typ Γ (σ (fsuc j)) (R.replace σ (N.lookup T.Γ (fsuc j)))) j hZ (λ ()))
  normal : N.Term n
  normal = R.lam (R.U a) (R.lam (R.var fzero) (R.shift (R.shift (P.expand t))))
  forward : R.Steps (P.expand code) normal
  forward = subst2 R.Steps (Action.expand-replace images T.Q.code) refl (Action.steps σ T.forward)
