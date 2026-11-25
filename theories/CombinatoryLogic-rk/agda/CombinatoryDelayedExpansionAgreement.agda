{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedExpansionAgreement where

-- Untyped beta agreement of the two explicit computations. This theorem
-- alone is deliberately NOT used to infer typing of evaluated programs.
-- The only compiler theorem is the original forward product expansion law.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
import CombinatoryDelayedSyntax as D
import CombinatoryDelayedEvaluation as Eval
import CombinatoryDelayedExpansion as Expand
import CombinatoryDelayedDataLaws as Data
import CombinatoryIntrinsicCertificates as C
import CombinatoryIntrinsicCertificatesNative as CN
import CombinatoryIntrinsicActions as Action
import CombinatoryExpansionTyping as E
import CombinatoryExpansionTypingNative as EN
import CombinatoryExpansionSubstitutions as Sub
import CombinatoryExpansionActions as RawAction
import CombinatoryProductExpansion as Product
import CombinatoryAnnotatedCode as A
import NativeTyping as N
import NativeAlgebra as Algebra
import NativeInversion as Inversion
import BoundedReduction as Raw
private module Code = A.Syntax A.CatalogueAtom
private variable n m l : Nat

tabulate-at : (m : Nat) (σ : Fin m → E.Shape n) (i : Fin m)
  → E.at (Expand.tabulate m σ) i ≡ σ i
tabulate-at zero σ ()
tabulate-at (suc m) σ i = St.fin-cases
  (λ i → E.at (Expand.tabulate (suc m) σ) i ≡ σ i) i refl
  (tabulate-at m (λ i → σ (fsuc i)))

map-at : (σ : Fin m → E.Shape n) (τ : E.Images m l) (i : Fin l)
  → E.at (Expand.map σ τ) i ≡ Raw.replace σ (E.at τ i)
map-at σ E.nil ()
map-at σ (E.cons t τ) i = St.fin-cases
  (λ i → E.at (Expand.map σ (E.cons t τ)) i ≡ Raw.replace σ (E.at (E.cons t τ) i))
  i refl (map-at σ τ)

tabulated : (m : Nat) (ρ : Fin m → Fin n) (i : Fin m)
  → N.Beta (C.expand (C.at (Eval.tabulate m (λ i → Code.var (ρ i))) i))
      (E.at (Expand.tabulate m (λ i → Raw.var (ρ i))) i)
tabulated m ρ i = Inversion.beta-path
  (cong C.expand (Data.tabulate-at m (λ i → Code.var (ρ i)) i)
    ∙ sym (tabulate-at m (λ i → Raw.var (ρ i)) i))

mutual
  type : (Γ : C.Context n) (A : D.Type n)
    → N.Beta (C.expand (Eval.type Γ A)) (Expand.type A)
  type Γ (D.Type.base A) = N.beta-refl
  type Γ (D.Type.universe r) = N.beta-refl
  type Γ (D.Type.product a b A B) =
    let d = Eval.type Γ A
        e = Eval.type (C.extend Γ a d) B
    in N.beta-trans
      (N.beta-trans (Inversion.beta-path (CN.expand-agrees (Eval.type Γ (D.Type.product a b A B))))
        (N.beta-trans (Product.product (Eval.declarations Γ) a b d e)
          (Inversion.beta-path (cong₂ Raw.pi (sym (CN.expand-agrees d)) (sym (CN.expand-agrees e))))))
      (Algebra.beta-pi (type Γ A) (type (C.extend Γ a d) B))
  type Γ (D.Type.decode r t) = term Γ t
  type Γ (D.Type.action Δ A σ) = N.beta-trans
    (Inversion.beta-path (Action.expand-replace (C.at (Eval.substitution Γ σ)) (Eval.type (Eval.context Δ) A)))
    (N.beta-trans (Algebra.beta-replace (λ i → C.expand (C.at (Eval.substitution Γ σ) i))
      (type (Eval.context Δ) A))
      (Algebra.beta-replace-images _ _ (substitution Γ σ) (Expand.type A)))

  term : (Γ : C.Context n) (t : D.Term n)
    → N.Beta (C.expand (Eval.term Γ t)) (Expand.term t)
  term Γ (D.Term.base t) = N.beta-refl
  term Γ (D.Term.universe r) = N.beta-refl
  term Γ D.Term.newest = N.beta-refl
  term Γ (D.Term.application a b A B f x) = Algebra.beta-app (term Γ f) (term Γ x)
  term Γ (D.Term.action Δ t σ) = N.beta-trans
    (Inversion.beta-path (Action.expand-replace (C.at (Eval.substitution Γ σ)) (Eval.term (Eval.context Δ) t)))
    (N.beta-trans (Algebra.beta-replace (λ i → C.expand (C.at (Eval.substitution Γ σ) i))
      (term (Eval.context Δ) t))
      (Algebra.beta-replace-images _ _ (substitution Γ σ) (Expand.term t)))

  substitution : (Γ : C.Context n) (σ : D.Substitution n m) (i : Fin m)
    → N.Beta (C.expand (C.at (Eval.substitution Γ σ) i)) (E.at (Expand.substitution σ) i)
  substitution Γ (D.Substitution.base σ) i = Inversion.beta-path (sym (Action.images-at σ i))
  substitution Γ (D.Substitution.empty Δ) ()
  substitution {n} Γ (D.Substitution.identity Δ) i = tabulated n (λ i → i) i
  substitution Γ (D.Substitution.weakening {n = n} Δ a A) i = tabulated n fsuc i
  substitution Γ (D.Substitution.pair a A σ t) i = St.fin-cases
    (λ i → N.Beta (C.expand (C.at (Eval.substitution Γ (D.Substitution.pair a A σ t)) i))
      (E.at (Expand.substitution (D.Substitution.pair a A σ t)) i))
    i (term Γ t) (substitution Γ σ)
  substitution Γ (D.Substitution.compose Δ σ τ) i =
    let s = Eval.substitution Γ σ
        t = Eval.substitution (Eval.context Δ) τ
    in N.beta-trans
      (Inversion.beta-path (cong C.expand (Data.map-at (C.at s) t i)
        ∙ Action.expand-replace (C.at s) (C.at t i)))
      (N.beta-trans (Algebra.beta-replace (λ j → C.expand (C.at s j)) (substitution (Eval.context Δ) τ i))
        (N.beta-trans (Algebra.beta-replace-images _ _ (substitution Γ σ) (E.at (Expand.substitution τ) i))
          (Inversion.beta-path (sym (map-at (E.at (Expand.substitution σ)) (Expand.substitution τ) i)))))

type-certificate : (Γ : C.Context n) (A : D.Type n)
  → E.Equal (C.expand (Eval.type Γ A)) (Expand.type A)
type-certificate Γ A = EN.quote-equality (type Γ A)
term-certificate : (Γ : C.Context n) (t : D.Term n)
  → E.Equal (C.expand (Eval.term Γ t)) (Expand.term t)
term-certificate Γ t = EN.quote-equality (term Γ t)
substitution-certificate : (Γ : C.Context n) (σ : D.Substitution n m) (i : Fin m)
  → E.Equal (C.expand (C.at (Eval.substitution Γ σ) i)) (E.at (Expand.substitution σ) i)
substitution-certificate Γ σ i = EN.quote-equality (substitution Γ σ i)
