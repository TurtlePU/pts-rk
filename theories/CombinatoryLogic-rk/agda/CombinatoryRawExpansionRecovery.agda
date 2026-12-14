{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRawExpansionRecovery where

-- Exact scoped endpoints are recovered from the total raw interpretation.
-- No condition is imposed on intermediate rule fields or equality witnesses.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Unit using (Unit; tt)
import BoundedReduction as R
import CombinatoryExpansionTyping as E
import CombinatoryExpansionActions as A
import CombinatoryExpansionSubstitutions as Sub
import CombinatoryExpansionRuleProofs as Code
import CombinatoryExpansionRulesSound as Lower
import ChurchRuleSemantics as Model
import CatalogueStages as St
import CombinatoryDataTree as D
open import CombinatoryRawExpansionData
open import CombinatoryRawExpansionSemantics
private variable n m : Nat

scope : E.Shape n → Term
scope (R.U r) = universe r
scope (R.var i) = free (St.index i)
scope (R.pi A B) = product (scope A) (scope B)
scope (R.lam A t) = function (scope A) (scope t)
scope (R.app f x) = application (scope f) (scope x)

decode-term : (t : E.Shape n) → decode (Code.term t) ≡ scope t
decode-term (R.U r) = cong universe (number-quoted r)
decode-term (R.var i) = cong free (number-quoted (St.index i))
decode-term (R.pi A B) = cong₂ product (decode-term A) (decode-term B)
decode-term (R.lam A t) = cong₂ function (decode-term A) (decode-term t)
decode-term (R.app f x) = cong₂ application (decode-term f) (decode-term x)

lift-agrees : (ν : Environment m) (σ : Fin n → E.Shape m)
  → (∀ i → ν (St.index i) ≡ σ i)
  → ∀ i → lift ν (St.index i) ≡ R.liftSubstitution σ i
lift-agrees ν σ h i = St.fin-cases
  (λ i → lift ν (St.index i) ≡ R.liftSubstitution σ i) i refl
  (λ j → cong R.shift (h j))

read-scope : (ν : Environment m) (σ : Fin n → E.Shape m)
  → (∀ i → ν (St.index i) ≡ σ i)
  → (t : E.Shape n) → read ν (scope t) ≡ R.replace σ t
read-scope ν σ h (R.U r) = refl
read-scope ν σ h (R.var i) = h i
read-scope ν σ h (R.pi A B) = cong₂ R.pi (read-scope ν σ h A)
  (read-scope (lift ν) (R.liftSubstitution σ) (lift-agrees ν σ h) B)
read-scope ν σ h (R.lam A t) = cong₂ R.lam (read-scope ν σ h A)
  (read-scope (lift ν) (R.liftSubstitution σ) (lift-agrees ν σ h) t)
read-scope ν σ h (R.app f x) = cong₂ R.app (read-scope ν σ h f) (read-scope ν σ h x)

canonical-fin : (i : Fin n) → canonical n (St.index i) ≡ R.var i
canonical-fin fzero = refl
canonical-fin (fsuc i) = cong R.shift (canonical-fin i)

expand-term : (t : E.Shape n) → expand (canonical n) (Code.term t) ≡ t
expand-term {n = n} t = cong (read (canonical n)) (decode-term t)
  ∙ read-scope (canonical n) R.var canonical-fin t ∙ Sub.replace-id t

canonical-valid : (Γ : E.Context n) → Valid Γ (canonical n) (Code.context Γ)
canonical-valid E.empty = tt
canonical-valid (E.extend {n = n} Γ A) =
  subst (E.Typing (E.extend Γ A) (R.var fzero))
    (sym (cong R.shift (expand-term A)) ∙ read-rename fsuc (canonical n) (decode (Code.term A)))
    (E.free fzero)
  , weaken-valid (canonical n) (Code.context Γ) (canonical-valid Γ)

recover-typing : {Γ : E.Context n} {t A : E.Shape n}
  → Typed (Code.context Γ) (Code.term t) (Code.term A) → E.Typing Γ t A
recover-typing {n = n} {Γ} {t} {A} h = subst₂ (E.Typing Γ)
  (expand-term t) (expand-term A) (h Γ (canonical n) (canonical-valid Γ))
  where
  subst₂ : {X Y : Set} (P : X → Y → Set) {x x′ : X} {y y′ : Y}
    → x ≡ x′ → y ≡ y′ → P x y → P x′ y′
  subst₂ P e f p = subst (λ x → P x _) e (subst (P _) f p)

recover-equality : {t u : E.Shape n} → Equal (Code.term t) (Code.term u) → E.Equal t u
recover-equality {n = n} {t} {u} h = subst (E.Equal t) (expand-term u)
  (subst (λ v → E.Equal v (expand (canonical n) (Code.term u))) (expand-term t) (h (canonical n)))

frame-agrees : (Γ : E.Context n) → frame (Code.context Γ) ≡ (n , Γ)
frame-agrees E.empty = refl
frame-agrees (E.extend {n = n} Γ A) = cong (λ γ → extend-frame γ (Code.term A)) (frame-agrees Γ)
  ∙ cong {B = λ _ → Frame} (λ T → suc n , E.extend Γ T) (expand-term A)

recover-wellformed : {Γ : E.Context n} → WellFormed (Code.context Γ) → E.WellFormed Γ
recover-wellformed {Γ = Γ} h = subst (λ γ → E.WellFormed (snd γ)) (frame-agrees Γ) h

tuple-quoted : (σ : E.Images n m) (i : Fin m) → tuple (Code.images σ) (St.index i) ≡ scope (E.at σ i)
tuple-quoted E.nil ()
tuple-quoted (E.cons t σ) i = St.fin-cases
  (λ i → tuple (Code.images (E.cons t σ)) (St.index i) ≡ scope (E.at (E.cons t σ) i))
  i (decode-term t) (tuple-quoted σ)

image-agrees : (σ : E.Images n m) (i : Fin m)
  → read (canonical n) (tuple (Code.images σ) (St.index i)) ≡ E.at σ i
image-agrees {n = n} σ i = cong (read (canonical n)) (tuple-quoted σ i)
  ∙ read-scope (canonical n) R.var canonical-fin (E.at σ i) ∙ Sub.replace-id (E.at σ i)

images-eta : (σ : E.Images n m) → Sub.images m (E.at σ) ≡ σ
images-eta E.nil = refl
images-eta (E.cons t σ) = cong (E.cons t) (images-eta σ)

recover-substitution : {Γ : E.Context n} {Δ : E.Context m} {σ : E.Images n m}
  → TypedSub (Code.context Γ) (Code.context Δ) (Code.images σ) → E.Substitution Γ Δ σ
recover-substitution {n = n} {Γ = Γ} {Δ = Δ} {σ = σ} h = subst (E.Substitution Γ Δ) (images-eta σ)
  (Sub.certify Δ (E.at σ) component)
  where
  ν : Environment n
  ν i = read (canonical n) (tuple (Code.images σ) i)
  valid : Valid Γ ν (Code.context Δ)
  valid = h Γ (canonical n) (canonical-valid Γ)
  component : (i : Fin _) → E.Typing Γ (E.at σ i) (R.replace (E.at σ) (E.lookup Δ i))
  component i = subst (λ t → E.Typing Γ t (R.replace (E.at σ) (E.lookup Δ i))) (image-agrees σ i)
    (subst (E.Typing Γ (ν (St.index i)))
      (cong (read ν) (decode-term (E.lookup Δ i)) ∙ read-scope ν (E.at σ) (image-agrees σ) (E.lookup Δ i))
      (subst (λ t → E.Typing Γ (ν t) (expand ν (Code.term (E.lookup Δ i)))) (number-quoted (St.index i))
        (Model.interpret Lower.model (Code.context-proof Δ i) Γ ν valid)))
