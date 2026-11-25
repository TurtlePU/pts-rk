{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryStrongRenaming where

-- Structural rename-typing/weakening for the independent source rules. Neither
-- native soundness nor a computed classifier is used in these deductions.
open import PTSPrelude
open import FiniteSyntax using (Fin; fsuc)
import CombinatoryStrongDeduction as S
import CombinatorySourceEquality as E
import CombinatoryRawBracket as Raw
import CombinatoryAnnotatedBracketProofs as Erasure
import CombinatoryPureRenaming as Pure
import CombinatoryPrefixReannotation as Prefix
import CatalogueBasis as Basis
import DependentBracketImages as Runtime
private variable l m n : Nat

private
  eq-path : {t u : Runtime.Code n} → t ≡ u → E._≈_ t u
  eq-path {t = t} p = subst (E._≈_ t) p E.refl≈

  replace-vars : (ρ : Fin m → Fin n) (t : Runtime.Code m)
    → Runtime.replace (λ i → Runtime.var (ρ i)) t ≡ Runtime.rename ρ t
  replace-vars ρ (Runtime.atom h) = refl
  replace-vars ρ (Runtime.identity-atom a) = refl
  replace-vars ρ (Runtime.i6 a b) = refl
  replace-vars ρ (Runtime.i7 a b) = refl
  replace-vars ρ (Runtime.p3 a b c) = refl
  replace-vars ρ (Runtime.classifier-atom h) = refl
  replace-vars ρ (Runtime.stage-atom s) = refl
  replace-vars ρ (Runtime.var i) = refl
  replace-vars ρ (Runtime._·_ f x) = cong₂ Runtime._·_ (replace-vars ρ f) (replace-vars ρ x)

  runtime-rename : (ρ : Fin m → Fin n) {t u : Runtime.Code m}
    → E._≈_ t u → E._≈_ (Runtime.rename ρ t) (Runtime.rename ρ u)
  runtime-rename ρ {t} {u} p = E.trans≈ (eq-path (sym (replace-vars ρ t)))
    (E.trans≈ (E.substitution (λ i → Runtime.var (ρ i)) (λ i → Runtime.var (ρ i)) p (λ i → E.refl≈))
      (eq-path (replace-vars ρ u)))

equality : (ρ : Fin m → Fin n) {t u : S.Code m}
  → E._≈_ (Raw.erase t) (Raw.erase u)
  → E._≈_ (Raw.erase (S.rename ρ t)) (Raw.erase (S.rename ρ u))
equality ρ {t} {u} p = E.trans≈ (eq-path (Erasure.erase-rename ρ t))
  (E.trans≈ (runtime-rename ρ p) (eq-path (sym (Erasure.erase-rename ρ u))))

product : (ρ : Fin m → Fin n) (a b : Nat) (D F : S.Code m)
  → S.rename ρ (S.product-code a b D F) ≡ S.product-code a b (S.rename ρ D) (S.rename ρ F)
product ρ a b D F = Pure.annotated ρ (Prefix.original (Basis.P a b))
  (Prefix.snoc (Prefix.snoc Prefix.empty D) F)

family : (ρ : Fin m → Fin n) (a b : Nat) (D : S.Code m)
  → S.rename ρ (S.family-type a b D) ≡ S.family-type a b (S.rename ρ D)
family ρ a b D = product ρ a zero D (S.sort-family a b D)
  ∙ cong (S.product-code a zero (S.rename ρ D))
      (Pure.constant ρ zero a (S.universe zero) D (S.universe b))

result : (ρ : Fin m → Fin n) (a b : Nat) (D F x : S.Code m)
  → S.rename ρ (S.family-application a b D F x)
    ≡ S.family-application a b (S.rename ρ D) (S.rename ρ F) (S.rename ρ x)
result ρ a b D F x = cong
  (λ E → S.application a zero (S.rename ρ D) E (S.rename ρ F) (S.rename ρ x))
  (Pure.constant ρ zero a (S.universe zero) D (S.universe b))

StrictRen : S.Context m → S.Context n → (Fin m → Fin n) → Set
StrictRen Γ Δ ρ = ∀ i → S.rename ρ (S.lookup Γ i) ≡ S.lookup Δ (ρ i)

rename-typing : {Γ : S.Context m} {Δ : S.Context n} {ρ : Fin m → Fin n} {t D : S.Code m}
  → StrictRen Γ Δ ρ → S.Typ Γ t D → S.Typ Δ (S.rename ρ t) (S.rename ρ D)
rename-typing h (S.universe-rule i) = S.universe-rule i
rename-typing {Δ = Δ} {ρ} h (S.atom-rule k) = subst (S.Typ Δ (S.atom k))
  (sym (Pure.rename-closed ρ _)) (S.atom-rule k)
rename-typing {Δ = Δ} {ρ} h (S.variable-rule i) = subst (S.Typ Δ (S.var (ρ i)))
  (sym (h i)) (S.variable-rule (ρ i))
rename-typing {Δ = Δ} {ρ} h (S.application-rule {a} {b} {D} {F} {f} {x} hD hF hf hx) =
  subst (S.Typ Δ (S.application a b (S.rename ρ D) (S.rename ρ F) (S.rename ρ f) (S.rename ρ x)))
    (sym (result ρ a b D F x))
    (S.application-rule (rename-typing h hD)
      (subst (S.Typ Δ (S.rename ρ F)) (family ρ a b D) (rename-typing h hF))
      (subst (S.Typ Δ (S.rename ρ f)) (product ρ a b D F) (rename-typing h hf))
      (rename-typing h hx))
rename-typing {ρ = ρ} h (S.conversion-rule {D = D} {E = F} ht hD e) =
  S.conversion-rule (rename-typing h ht) (rename-typing h hD) (equality ρ {t = D} {u = F} e)

weakening : {Γ : S.Context n} {D t A : S.Code n}
  → S.Typ Γ t A → S.Typ (S.extend Γ D) (S.rename fsuc t) (S.rename fsuc A)
weakening = rename-typing (λ i → refl)

import CatalogueStages as Stages

-- Well-formed source contexts provide actual source sort derivations for
-- every declaration, with all enclosing shifts derived by weakening.
lookup-sorted : {Γ : S.Context n} → S.WellFormed Γ → (i : Fin n)
  → Σ Nat (λ r → S.Typ Γ (S.lookup Γ i) (S.universe r))
lookup-sorted S.wf-empty ()
lookup-sorted {Γ = S.extend Γ D} (S.wf-extend {r = r} wf hD) i = Stages.fin-cases
  (λ i → Σ Nat (λ r → S.Typ (S.extend Γ D) (S.lookup (S.extend Γ D) i) (S.universe r))) i
  (r , weakening hD)
  (λ j → fst (lookup-sorted wf j) , weakening (snd (lookup-sorted wf j)))

rename-runtime-equality : (ρ : Fin m → Fin n) {t u : Runtime.Code m}
  → E._≈_ t u → E._≈_ (Runtime.rename ρ t) (Runtime.rename ρ u)
rename-runtime-equality = runtime-rename
