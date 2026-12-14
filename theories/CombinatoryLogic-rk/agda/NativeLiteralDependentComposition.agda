{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralDependentComposition where

open import PTSPrelude
open import Cubical.Foundations.Prelude using (subst2)
open import FiniteSyntax using (Fin; fzero; fsuc)
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralProgramSubstitution as Action
import NativeLiteralConstantDomain as CD
import NativeTyping as N
import NativeAlgebra as A
import NativeLeibniz as L
import NativeSubstitution as Sub
import NativeConfluence as Conf
import NativeCombinators as NC
import BoundedReduction as R

family : ∀ {n} → N.Term n → N.Term n → N.Term n
family D F = R.pi D (R.app (R.shift F) (R.var fzero))
family-sorted : ∀ {n d c} {Γ : N.Context n} {D F}
  → N.Typ Γ D (R.U d) → N.Typ Γ F (L.arrow D (R.U c))
  → N.Typ Γ (family D F) (R.U (max (suc d) c))
family-sorted hD hF = N.product hD (L.arrow-apply (L.weaken-arrow hF) (N.lookup-var fzero))
family-replace : ∀ {m n} (σ : Fin m → N.Term n) D F
  → R.replace σ (family D F) ≡ family (R.replace σ D) (R.replace σ F)
family-replace σ D F = cong (R.pi (R.replace σ D))
  (cong (λ z → R.app z (R.var fzero)) (A.replace-shift σ F))

compose : ∀ {n} (a d c : Nat) → P.Code n → P.Code n → P.Code n → P.Code n → P.Code n → P.Code n
compose a d c A D F f g =
  P.apply (P.apply (P.apply (P.apply (P.apply (P.atom (At.S1 a d c zero)) A)
    (P.constant a zero A (P.universe d) D))
    (P.constant a (suc d) A (P.arrow d zero D (P.universe c)) F))
    (P.constant a (max (suc d) c) A (P.apply (P.apply (P.atom (At.P1 d c)) D) F) f)) g

module Template (a d c : Nat) where
  private
    Γ₁ = N.extend N.empty (R.U a)
    Γ₂ = N.extend Γ₁ (R.U d)
    Γ₃ = N.extend Γ₂ (L.arrow (R.var fzero) (R.U c))
    Γ₄ = N.extend Γ₃ (family (R.var (fsuc fzero)) (R.var fzero))
  Γ : N.Context 5
  Γ = N.extend Γ₄ (L.arrow (R.var (fsuc (fsuc (fsuc fzero)))) (R.var (fsuc (fsuc fzero))))
  wf : N.WellFormed Γ
  wf = N.wf-extend (N.wf-extend
    (N.wf-extend (N.wf-extend (N.wf-extend N.wf-empty (N.universe a)) (N.universe d))
      (L.arrow-sorted (N.lookup-var fzero) (N.universe c)))
    (family-sorted (N.lookup-var (fsuc fzero)) (N.lookup-var fzero)))
    (L.arrow-sorted (N.lookup-var (fsuc (fsuc (fsuc fzero)))) (N.lookup-var (fsuc (fsuc fzero))))
  A D F f g : P.Code 5
  A = P.free (fsuc (fsuc (fsuc (fsuc fzero))))
  D = P.free (fsuc (fsuc (fsuc fzero)))
  F = P.free (fsuc (fsuc fzero))
  f = P.free (fsuc fzero)
  g = P.free fzero
  hA : N.Typ Γ (P.expand A) (R.U a)
  hA = N.lookup-var (fsuc (fsuc (fsuc (fsuc fzero))))
  hD : N.Typ Γ (P.expand D) (R.U d)
  hD = N.lookup-var (fsuc (fsuc (fsuc fzero)))
  hF : N.Typ Γ (P.expand F) (L.arrow (P.expand D) (R.U c))
  hF = N.lookup-var (fsuc (fsuc fzero))
  hf : N.Typ Γ (P.expand f) (family (P.expand D) (P.expand F))
  hf = N.lookup-var (fsuc fzero)
  hg : N.Typ Γ (P.expand g) (L.arrow (P.expand A) (P.expand D))
  hg = N.lookup-var fzero
  B = P.constant a zero A (P.universe d) D
  C = P.constant a (suc d) A (P.arrow d zero D (P.universe c)) F
  product = P.apply (P.apply (P.atom (At.P1 d c)) D) F
  ff = P.constant a (max (suc d) c) A product f
  s = P.atom {n = 5} (At.S1 a d c zero)
  p1 = P.apply s A
  p2 = P.apply p1 B
  p3 = P.apply p2 C
  p4 = P.apply p3 ff
  code = P.apply p4 g
  hB = P.constant-typed {D = A} {E = P.universe d} {t = D} a zero hA (N.universe d) hD
  hC = P.constant-typed {D = A} {E = P.arrow d zero D (P.universe c)} {t = F} a (suc d)
    hA (P.arrow-typed {D = D} {E = P.universe c} d zero hD (N.universe c))
    (N.conversion hF (P.arrow-typed {D = D} {E = P.universe c} d zero hD (N.universe c))
      (N.beta-sym (Conf.steps-beta (P.arrow-forward d zero D (P.universe c)))))
  hProduct = N.application (N.application (At.scheme-typed Γ (At.P1 d c)) hD) hF
  hff = P.constant-typed {D = A} {E = product} {t = f} a (max (suc d) c) hA hProduct
    (N.conversion hf hProduct (N.beta-sym (Conf.steps-beta (NC.P-beta d c (P.expand D) (P.expand F)))))
  typed : P.Typed Γ code
  typed = h5
    where
    h0 : P.Typed Γ s
    h0 = At.classifier (At.S1 a d c zero) , At.scheme-typed Γ (At.S1 a d c zero)
    h1 : P.Typed Γ p1
    h1 = P.apply-forward {f = s} {x = A} wf h0 hA R.done N.beta-refl
    h2 : P.Typed Γ p2
    h2 = P.apply-forward {f = p1} {x = B} wf h1 hB (R.rounds-sound 2 (P.expand p1)) (CD.beta-rounds 4 refl)
    h3 : P.Typed Γ p3
    h3 = P.apply-forward {f = p2} {x = C} wf h2 hC (R.rounds-sound 4 (P.expand p2)) (CD.beta-rounds 4 refl)
    h4 : P.Typed Γ p4
    h4 = P.apply-forward {f = p3} {x = ff} wf h3 hff (R.rounds-sound 4 (P.expand p3)) (CD.beta-rounds 4 refl)
    h5 : P.Typed Γ code
    h5 = P.apply-forward {f = p4} {x = g} wf h4 hg (R.rounds-sound 4 (P.expand p4)) (CD.beta-rounds 4 refl)
  normal : N.Term 5
  normal = R.lam (P.expand A) (R.app (R.var (fsuc (fsuc fzero)))
    (R.app (R.var (fsuc fzero)) (R.var fzero)))
  classifier : N.Term 5
  classifier = R.pi (P.expand A) (R.app (R.shift (P.expand F))
    (R.app (R.shift (P.expand g)) (R.var fzero)))
  forward : R.Steps (P.expand code) normal
  forward = R.rounds-sound 4 (P.expand code)
  normal-typed : N.Typ Γ normal classifier
  normal-typed = N.abstraction hA (N.application (N.lookup-var (fsuc (fsuc fzero)))
    (L.arrow-apply (N.lookup-var (fsuc fzero)) (N.lookup-var fzero)))
  precisely-typed : N.Typ Γ (P.expand code) classifier
  precisely-typed = P.retype-forward {t = code} wf typed normal-typed forward

module Instance {n : Nat} (a d c : Nat) (A D F f g : P.Code n) where
  module T = Template a d c
  images : Fin 5 → P.Code n
  images i = R.caseFin i g (λ j → R.caseFin j f (λ l → R.caseFin l F
    (λ m → R.caseFin m D (λ o → R.caseFin o A (λ ())))))
  σ : Fin 5 → N.Term n
  σ i = P.expand (images i)
  code : P.Code n
  code = compose a d c A D F f g
  classifier : N.Term n
  classifier = R.pi (P.expand A) (R.app (R.shift (P.expand F))
    (R.app (R.shift (P.expand g)) (R.var fzero)))
  typed : {Γ : N.Context n} → N.Typ Γ (P.expand A) (R.U a)
    → N.Typ Γ (P.expand D) (R.U d) → N.Typ Γ (P.expand F) (L.arrow (P.expand D) (R.U c))
    → N.Typ Γ (P.expand f) (family (P.expand D) (P.expand F))
    → N.Typ Γ (P.expand g) (L.arrow (P.expand A) (P.expand D))
    → N.Typ Γ (P.expand code) classifier
  typed {Γ} hA hD hF hf hg = Action.typed images valid {t = T.code} T.precisely-typed
    where
    valid : Sub.TypedSub T.Γ Γ σ
    valid i = A.fin-cases (λ i → N.Typ Γ (σ i) (R.replace σ (N.lookup T.Γ i))) i
      (subst (N.Typ Γ (P.expand g)) (sym (L.arrow-replace σ (P.expand T.A) (P.expand T.D))) hg)
      (λ j → A.fin-cases (λ j → N.Typ Γ (σ (fsuc j)) (R.replace σ (N.lookup T.Γ (fsuc j)))) j
        (subst (N.Typ Γ (P.expand f)) (sym (family-replace σ (P.expand T.D) (P.expand T.F))) hf)
        (λ l → A.fin-cases (λ l → N.Typ Γ (σ (fsuc (fsuc l)))
          (R.replace σ (N.lookup T.Γ (fsuc (fsuc l))))) l
          (subst (N.Typ Γ (P.expand F)) (sym (L.arrow-replace σ (P.expand T.D) (R.U c))) hF)
          (λ m → A.fin-cases (λ m → N.Typ Γ (σ (fsuc (fsuc (fsuc m))))
            (R.replace σ (N.lookup T.Γ (fsuc (fsuc (fsuc m)))))) m hD
            (λ o → A.fin-cases (λ o → N.Typ Γ (σ (fsuc (fsuc (fsuc (fsuc o)))))
              (R.replace σ (N.lookup T.Γ (fsuc (fsuc (fsuc (fsuc o))))))) o hA (λ ())))))
  normal : N.Term n
  normal = R.lam (P.expand A) (R.app (R.shift (P.expand f))
    (R.app (R.shift (P.expand g)) (R.var fzero)))
  forward : R.Steps (P.expand code) normal
  forward = subst2 R.Steps (Action.expand-replace images T.code) refl (Action.steps σ T.forward)
