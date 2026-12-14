{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralDependentApply where

-- Literal S application with all five original dependent premises explicit.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (subst2)
open import FiniteSyntax using (Fin; fzero; fsuc)
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralProgramSubstitution as Action
import NativeLiteralDependentComposition as Dep
import NativeTyping as N
import NativeSubstitution as Sub
import NativeAlgebra as A
import NativeLeibniz as L
import BoundedReduction as R

family : ∀ {n} → N.Term n → N.Term n → N.Term n
family = Dep.family
binary-sort : ∀ {n} → N.Term n → N.Term n → Nat → N.Term n
binary-sort A B c = R.pi A (R.pi (R.app (R.shift B) (R.var fzero)) (R.U c))
function : ∀ {n} → N.Term n → N.Term n → N.Term n → N.Term n
function A B C = R.pi A (R.pi (R.app (R.shift B) (R.var fzero))
  (R.app (R.app (R.shift (R.shift C)) (R.var (fsuc fzero))) (R.var fzero)))
result : ∀ {n} → N.Term n → N.Term n → N.Term n → N.Term n
result A C g = R.pi A (R.app (R.app (R.shift C) (R.var fzero))
  (R.app (R.shift g) (R.var fzero)))

binary-replace : ∀ {m n} (σ : Fin m → N.Term n) A B c
  → R.replace σ (binary-sort A B c) ≡ binary-sort (R.replace σ A) (R.replace σ B) c
binary-replace σ A B c = cong (λ z → R.pi (R.replace σ A) (R.pi (R.app z (R.var fzero)) (R.U c)))
  (A.replace-shift σ B)
function-replace : ∀ {m n} (σ : Fin m → N.Term n) A B C
  → R.replace σ (function A B C) ≡ function (R.replace σ A) (R.replace σ B) (R.replace σ C)
function-replace σ A B C = cong (R.pi (R.replace σ A))
  (cong₂ R.pi (cong (λ z → R.app z (R.var fzero)) (A.replace-shift σ B))
    (cong (λ z → R.app (R.app z (R.var (fsuc fzero))) (R.var fzero))
      (A.replace-shift (R.liftSubstitution σ) (R.shift C) ∙ cong R.shift (A.replace-shift σ C))))
result-replace : ∀ {m n} (σ : Fin m → N.Term n) A C g
  → R.replace σ (result A C g) ≡ result (R.replace σ A) (R.replace σ C) (R.replace σ g)
result-replace σ A C g = cong (R.pi (R.replace σ A))
  (cong₂ R.app (cong (λ z → R.app z (R.var fzero)) (A.replace-shift σ C))
    (cong (λ z → R.app z (R.var fzero)) (A.replace-shift σ g)))

apply : ∀ {n} (a b c : Nat) → P.Code n → P.Code n → P.Code n → P.Code n → P.Code n → P.Code n
apply a b c A B C f g = P.apply (P.apply (P.apply (P.apply (P.apply
  (P.atom (At.S1 a b c zero)) A) B) C) f) g

module Template (a b c : Nat) where
  private
    Γ₁ = N.extend N.empty (R.U a)
    Γ₂ = N.extend Γ₁ (L.arrow (R.var fzero) (R.U b))
    Γ₃ = N.extend Γ₂ (binary-sort (R.var (fsuc fzero)) (R.var fzero) c)
    Γ₄ = N.extend Γ₃ (function (R.var (fsuc (fsuc fzero))) (R.var (fsuc fzero)) (R.var fzero))
  Γ = N.extend Γ₄ (family (R.var (fsuc (fsuc (fsuc fzero)))) (R.var (fsuc (fsuc fzero))))
  A B C f g : P.Code 5
  A = P.free (fsuc (fsuc (fsuc (fsuc fzero))))
  B = P.free (fsuc (fsuc (fsuc fzero)))
  C = P.free (fsuc (fsuc fzero))
  f = P.free (fsuc fzero)
  g = P.free fzero
  code = apply a b c A B C f g
  typed : N.Typ Γ (P.expand code) (result (P.expand A) (P.expand C) (P.expand g))
  typed = N.application (N.application (N.application (N.application
    (N.application (At.scheme-typed Γ (At.S1 a b c zero)) (N.lookup-var (fsuc (fsuc (fsuc (fsuc fzero))))))
    (N.lookup-var (fsuc (fsuc (fsuc fzero))))) (N.lookup-var (fsuc (fsuc fzero))))
    (N.lookup-var (fsuc fzero))) (N.lookup-var fzero)
  normal : N.Term 5
  normal = R.lam (P.expand A) (R.app (R.app (R.shift (P.expand f)) (R.var fzero))
    (R.app (R.shift (P.expand g)) (R.var fzero)))
  forward : R.Steps (P.expand code) normal
  forward = R.rounds-sound 5 (P.expand code)

module Instance {n : Nat} (a b c : Nat) (A B C f g : P.Code n) where
  module T = Template a b c
  images : Fin 5 → P.Code n
  images i = R.caseFin i g (λ j → R.caseFin j f (λ k → R.caseFin k C
    (λ l → R.caseFin l B (λ m → R.caseFin m A (λ ())))))
  σ : Fin 5 → N.Term n
  σ i = P.expand (images i)
  code = apply a b c A B C f g
  typed : {Γ : N.Context n} → N.Typ Γ (P.expand A) (R.U a)
    → N.Typ Γ (P.expand B) (L.arrow (P.expand A) (R.U b))
    → N.Typ Γ (P.expand C) (binary-sort (P.expand A) (P.expand B) c)
    → N.Typ Γ (P.expand f) (function (P.expand A) (P.expand B) (P.expand C))
    → N.Typ Γ (P.expand g) (family (P.expand A) (P.expand B))
    → N.Typ Γ (P.expand code) (result (P.expand A) (P.expand C) (P.expand g))
  typed {Γ} hA hB hC hf hg = subst (N.Typ Γ (P.expand code))
    (result-replace σ (P.expand T.A) (P.expand T.C) (P.expand T.g))
    (Action.typed images valid {t = T.code} T.typed)
    where
    valid : Sub.TypedSub T.Γ Γ σ
    valid i = A.fin-cases (λ i → N.Typ Γ (σ i) (R.replace σ (N.lookup T.Γ i))) i
      (subst (N.Typ Γ (P.expand g)) (sym (Dep.family-replace σ (P.expand T.A) (P.expand T.B))) hg)
      (λ j → A.fin-cases (λ j → N.Typ Γ (σ (fsuc j)) (R.replace σ (N.lookup T.Γ (fsuc j)))) j
        (subst (N.Typ Γ (P.expand f)) (sym (function-replace σ (P.expand T.A) (P.expand T.B) (P.expand T.C))) hf)
        (λ k → A.fin-cases (λ k → N.Typ Γ (σ (fsuc (fsuc k))) (R.replace σ (N.lookup T.Γ (fsuc (fsuc k))))) k
          (subst (N.Typ Γ (P.expand C)) (sym (binary-replace σ (P.expand T.A) (P.expand T.B) c)) hC)
          (λ l → A.fin-cases (λ l → N.Typ Γ (σ (fsuc (fsuc (fsuc l)))) (R.replace σ (N.lookup T.Γ (fsuc (fsuc (fsuc l)))))) l
            (subst (N.Typ Γ (P.expand B)) (sym (L.arrow-replace σ (P.expand T.A) (R.U b))) hB)
            (λ m → A.fin-cases (λ m → N.Typ Γ (σ (fsuc (fsuc (fsuc (fsuc m)))))
              (R.replace σ (N.lookup T.Γ (fsuc (fsuc (fsuc (fsuc m))))))) m hA (λ ())))))
  normal : N.Term n
  normal = R.lam (P.expand A) (R.app (R.app (R.shift (P.expand f)) (R.var fzero))
    (R.app (R.shift (P.expand g)) (R.var fzero)))
  forward : R.Steps (P.expand code) normal
  forward = subst2 R.Steps (Action.expand-replace images T.code) refl (Action.steps σ T.forward)
