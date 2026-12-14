{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralDoubleMap where

-- Apply one supplied dependent function under the two polymorphic binders.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (subst2)
open import FiniteSyntax using (Fin; fzero; fsuc)
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralProgramSubstitution as Action
import NativeLiteralConstantDomain as CD
import NativeLiteralDependentComposition as Dep
import NativeLiteralDependentVaryingComposition as DVC
import NativeLiteralDependentVaryingApply as Apply
import NativeLiteralVaryingComposition as VC
import NativeTyping as N
import NativeSubstitution as Sub
import NativeAlgebra as A
import NativeLeibniz as L
import BoundedReduction as R

input : ∀ {n} → Nat → Nat → N.Term n → N.Term n
input a b D = R.pi (R.U a) (R.pi (R.pi (R.var fzero) (R.U b)) (R.shift (R.shift D)))
output : ∀ {n} → Nat → Nat → N.Term n → N.Term n → N.Term n
output a b F G = R.pi (R.U a) (R.pi (R.pi (R.var fzero) (R.U b))
  (R.app (R.shift (R.shift F))
    (R.app (R.app (R.shift (R.shift G)) (R.var (fsuc fzero))) (R.var fzero))))

module Recipe {n : Nat} (a b d c : Nat) (D F h G : P.Code n) where
  X Y : P.Code n
  X = P.universe a
  Y = P.atom (At.I6 a b)
  r = max (suc d) c
  DF = P.constant zero zero X (P.universe d) D
  FT = P.arrow d zero D (P.universe c)
  EF = P.constant zero (suc d) X FT F
  HT = P.apply (P.apply (P.atom (At.P1 d c)) D) F
  HF = P.constant zero r X HT h
  module Result = Apply.Instance zero (suc a) d c X Y DF EF HF G
  code = Result.code

module Template (a b d c : Nat) where
  Γ1 = N.extend N.empty (R.U d)
  Γ2 = N.extend Γ1 (L.arrow (R.var fzero) (R.U c))
  Γ3 = N.extend Γ2 (Dep.family (R.var (fsuc fzero)) (R.var fzero))
  Γ = N.extend Γ3 (input a b (R.var (fsuc (fsuc fzero))))
  wf : N.WellFormed Γ
  wf = N.wf-extend (N.wf-extend (N.wf-extend (N.wf-extend N.wf-empty (N.universe d))
    (L.arrow-sorted (N.lookup-var fzero) (N.universe c)))
    (Dep.family-sorted (N.lookup-var (fsuc fzero)) (N.lookup-var fzero)))
    (N.product (N.universe a) (N.product (L.arrow-sorted (N.lookup-var fzero) (N.universe b))
      (N.lookup-var (fsuc (fsuc (fsuc (fsuc fzero)))))))
  D F h G : P.Code 4
  D = P.free (fsuc (fsuc (fsuc fzero)))
  F = P.free (fsuc (fsuc fzero))
  h = P.free (fsuc fzero)
  G = P.free fzero
  hD : N.Typ Γ (P.expand D) (R.U d)
  hD = N.lookup-var (fsuc (fsuc (fsuc fzero)))
  hF : N.Typ Γ (P.expand F) (L.arrow (P.expand D) (R.U c))
  hF = N.lookup-var (fsuc (fsuc fzero))
  hh : N.Typ Γ (P.expand h) (Dep.family (P.expand D) (P.expand F))
  hh = N.lookup-var (fsuc fzero)
  hG : N.Typ Γ (P.expand G) (input a b (P.expand D))
  hG = N.lookup-var fzero
  module Q = Recipe a b d c D F h G
  hX = N.universe {Γ = Γ} a
  hY = At.scheme-typed Γ (At.I6 a b)
  hDF = P.constant-typed {D = Q.X} {E = P.universe d} {t = D} zero zero hX (N.universe d) hD
  hFT = P.arrow-typed {D = D} {E = P.universe c} d zero hD (N.universe c)
  hEF = N.conversion
    (P.constant-typed {D = Q.X} {E = Q.FT} {t = F} zero (suc d) hX hFT
      (N.conversion hF hFT (CD.beta-rounds 4 refl)))
    (N.product hX (L.arrow-sorted (L.arrow-apply (L.weaken-arrow hDF) (N.lookup-var fzero)) (N.universe c)))
    (CD.beta-rounds 4 refl)
  hHT = N.application (N.application (At.scheme-typed Γ (At.P1 d c)) hD) hF
  hHF = N.conversion
    (P.constant-typed {D = Q.X} {E = Q.HT} {t = h} zero Q.r hX hHT
      (N.conversion hh hHT (CD.beta-rounds 4 refl)))
    (DVC.input-sorted hX hDF hEF) (CD.beta-rounds 4 refl)
  hG′ = N.conversion hG (VC.input-sorted hX hY hDF) (CD.beta-rounds 4 refl)
  typed = Q.Result.typed hX hY hDF hEF hHF hG′
  normal : N.Term 4
  normal = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
    (R.app (R.var (fsuc (fsuc (fsuc fzero))))
      (R.app (R.app (R.var (fsuc (fsuc fzero))) (R.var (fsuc fzero))) (R.var fzero))))
  classifier = output a b (P.expand F) (P.expand G)
  normal-typed : N.Typ Γ normal classifier
  normal-typed = N.abstraction hX
    (N.abstraction (L.arrow-sorted (N.lookup-var fzero) (N.universe b))
      (N.application (Sub.weakening (Sub.weakening hh))
        (N.application (N.application (Sub.weakening (Sub.weakening hG))
          (N.lookup-var (fsuc fzero))) (N.lookup-var fzero))))
  forward : R.Steps (P.expand Q.code) normal
  forward = R.steps-trans Q.Result.forward (R.rounds-sound 4 Q.Result.normal)
  precisely-typed : N.Typ Γ (P.expand Q.code) classifier
  precisely-typed = P.retype-forward {t = Q.code} wf (_ , typed) normal-typed forward

module Instance (a b d c : Nat) (D F h G : P.Code zero) where
  module T = Template a b d c
  module Q = Recipe a b d c D F h G
  code = Q.code
  images : Fin 4 → P.Code zero
  images i = R.caseFin i G (λ j → R.caseFin j h (λ k → R.caseFin k F (λ l → R.caseFin l D (λ ()))) )
  σ : Fin 4 → N.Term zero
  σ i = P.expand (images i)
  classifier = output a b (P.expand F) (P.expand G)
  typed : N.Typ N.empty (P.expand D) (R.U d)
    → N.Typ N.empty (P.expand F) (L.arrow (P.expand D) (R.U c))
    → N.Typ N.empty (P.expand h) (Dep.family (P.expand D) (P.expand F))
    → N.Typ N.empty (P.expand G) (input a b (P.expand D))
    → N.Typ N.empty (P.expand code) classifier
  typed hD hF hh hG = Action.typed images valid {t = T.Q.code} T.precisely-typed
    where
    valid : Sub.TypedSub T.Γ N.empty σ
    valid i = A.fin-cases (λ i → N.Typ N.empty (σ i) (R.replace σ (N.lookup T.Γ i))) i hG
      (λ j → A.fin-cases (λ j → N.Typ N.empty (σ (fsuc j)) (R.replace σ (N.lookup T.Γ (fsuc j)))) j hh
        (λ k → A.fin-cases (λ k → N.Typ N.empty (σ (fsuc (fsuc k))) (R.replace σ (N.lookup T.Γ (fsuc (fsuc k)))) ) k hF
          (λ l → A.fin-cases (λ l → N.Typ N.empty (σ (fsuc (fsuc (fsuc l)))) (R.replace σ (N.lookup T.Γ (fsuc (fsuc (fsuc l))))) ) l hD (λ ()))))
  normal : N.Term zero
  normal = R.lam (R.U a) (R.lam (R.pi (R.var fzero) (R.U b))
    (R.app (R.shift (R.shift (P.expand h)))
      (R.app (R.app (R.shift (R.shift (P.expand G))) (R.var (fsuc fzero))) (R.var fzero))))
  forward : R.Steps (P.expand code) normal
  forward = subst2 R.Steps (Action.expand-replace images T.Q.code) refl (Action.steps σ T.forward)
