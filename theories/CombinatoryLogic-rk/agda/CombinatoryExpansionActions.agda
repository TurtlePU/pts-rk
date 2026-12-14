{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryExpansionActions where

-- Admissibility in the independent six-rule certificate calculus. Structural
-- binder algebra mirrors the original raw syntax, without importing any
-- native typing, checker, semantic model, or soundness/quotation theorem.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import BoundedReduction
open import CatalogueStages using (fin-cases)
import CombinatoryExpansionTyping as E
open import CombinatoryExpansionSubstitutions using (replace-cong; replace-rename; replace-id)
import CombinatoryExpansionSubstitutions as Finite
private variable l m n : Nat

rename-cong : (ρ τ : Fin m → Fin n) → (∀ i → ρ i ≡ τ i)
  → (t : E.Shape m) → rename ρ t ≡ rename τ t
rename-cong ρ τ h (U i) = refl
rename-cong ρ τ h (var i) = cong var (h i)
rename-cong ρ τ h (pi A B) = cong₂ pi (rename-cong ρ τ h A)
  (rename-cong (liftRenaming ρ) (liftRenaming τ)
    (λ i → caseFin-rel _≡_ i fzero (λ j → fsuc (ρ j))
      fzero (λ j → fsuc (τ j)) refl (λ j → cong fsuc (h j))) B)
rename-cong ρ τ h (lam A b) = cong₂ lam (rename-cong ρ τ h A)
  (rename-cong (liftRenaming ρ) (liftRenaming τ)
    (λ i → caseFin-rel _≡_ i fzero (λ j → fsuc (ρ j))
      fzero (λ j → fsuc (τ j)) refl (λ j → cong fsuc (h j))) b)
rename-cong ρ τ h (app f y) = cong₂ app (rename-cong ρ τ h f) (rename-cong ρ τ h y)

rename-compose : (ρ : Fin l → Fin m) (τ : Fin m → Fin n)
  (t : E.Shape l) → rename τ (rename ρ t) ≡ rename (λ i → τ (ρ i)) t
rename-compose ρ τ (U i) = refl
rename-compose ρ τ (var i) = refl
rename-compose ρ τ (pi A B) = cong₂ pi (rename-compose ρ τ A)
  (rename-compose (liftRenaming ρ) (liftRenaming τ) B ∙
   rename-cong _ _ (λ i → fin-cases (λ i → liftRenaming τ (liftRenaming ρ i)
     ≡ liftRenaming (λ j → τ (ρ j)) i) i refl (λ j → refl)) B)
rename-compose ρ τ (lam A b) = cong₂ lam (rename-compose ρ τ A)
  (rename-compose (liftRenaming ρ) (liftRenaming τ) b ∙
   rename-cong _ _ (λ i → fin-cases (λ i → liftRenaming τ (liftRenaming ρ i)
     ≡ liftRenaming (λ j → τ (ρ j)) i) i refl (λ j → refl)) b)
rename-compose ρ τ (app f y) = cong₂ app (rename-compose ρ τ f) (rename-compose ρ τ y)

rename-shift : (ρ : Fin m → Fin n) (t : E.Shape m)
  → rename (liftRenaming ρ) (shift t) ≡ shift (rename ρ t)
rename-shift ρ t = rename-compose fsuc (liftRenaming ρ) t
  ∙ sym (rename-compose ρ fsuc t)

rename-replace : (σ : Fin l → E.Shape m) (ρ : Fin m → Fin n)
  (t : E.Shape l) → rename ρ (replace σ t) ≡ replace (λ i → rename ρ (σ i)) t
rename-replace σ ρ (U i) = refl
rename-replace σ ρ (var i) = refl
rename-replace σ ρ (pi A B) = cong₂ pi (rename-replace σ ρ A)
  (rename-replace (liftSubstitution σ) (liftRenaming ρ) B ∙
   replace-cong _ _ (λ i → fin-cases (λ i → rename (liftRenaming ρ) (liftSubstitution σ i)
     ≡ liftSubstitution (λ j → rename ρ (σ j)) i)
     i refl (λ j → rename-shift ρ (σ j))) B)
rename-replace σ ρ (lam A b) = cong₂ lam (rename-replace σ ρ A)
  (rename-replace (liftSubstitution σ) (liftRenaming ρ) b ∙
   replace-cong _ _ (λ i → fin-cases (λ i → rename (liftRenaming ρ) (liftSubstitution σ i)
     ≡ liftSubstitution (λ j → rename ρ (σ j)) i)
     i refl (λ j → rename-shift ρ (σ j))) b)
rename-replace σ ρ (app f y) = cong₂ app (rename-replace σ ρ f) (rename-replace σ ρ y)

replace-shift : (σ : Fin m → E.Shape n) (t : E.Shape m)
  → replace (liftSubstitution σ) (shift t) ≡ shift (replace σ t)
replace-shift σ t = replace-rename fsuc (liftSubstitution σ) t
  ∙ sym (rename-replace σ fsuc t)

replace-compose : (σ : Fin l → E.Shape m) (τ : Fin m → E.Shape n)
  (t : E.Shape l) → replace τ (replace σ t) ≡ replace (λ i → replace τ (σ i)) t
replace-compose σ τ (U i) = refl
replace-compose σ τ (var i) = refl
replace-compose σ τ (pi A B) = cong₂ pi (replace-compose σ τ A)
  (replace-compose (liftSubstitution σ) (liftSubstitution τ) B ∙
   replace-cong _ _ (λ i → fin-cases (λ i → replace (liftSubstitution τ) (liftSubstitution σ i)
     ≡ liftSubstitution (λ j → replace τ (σ j)) i)
     i refl (λ j → replace-shift τ (σ j))) B)
replace-compose σ τ (lam A b) = cong₂ lam (replace-compose σ τ A)
  (replace-compose (liftSubstitution σ) (liftSubstitution τ) b ∙
   replace-cong _ _ (λ i → fin-cases (λ i → replace (liftSubstitution τ) (liftSubstitution σ i)
     ≡ liftSubstitution (λ j → replace τ (σ j)) i)
     i refl (λ j → replace-shift τ (σ j))) b)
replace-compose σ τ (app f y) = cong₂ app (replace-compose σ τ f) (replace-compose σ τ y)

substitute-shift : (t u : E.Shape n) → substitute (shift t) u ≡ t
substitute-shift t u = replace-rename fsuc (single u) t ∙ replace-id t

rename-substitute : (ρ : Fin m → Fin n) (b : E.Shape (suc m)) (u : E.Shape m)
  → rename ρ (substitute b u) ≡ substitute (rename (liftRenaming ρ) b) (rename ρ u)
rename-substitute ρ b u = rename-replace (single u) ρ b
  ∙ replace-cong _ _ (λ i → fin-cases
    (λ i → rename ρ (single u i) ≡ single (rename ρ u) (liftRenaming ρ i))
    i refl (λ j → refl)) b
  ∙ sym (replace-rename (liftRenaming ρ) (single (rename ρ u)) b)

replace-substitute : (σ : Fin m → E.Shape n) (b : E.Shape (suc m)) (u : E.Shape m)
  → replace σ (substitute b u) ≡ substitute (replace (liftSubstitution σ) b) (replace σ u)
replace-substitute σ b u = replace-compose (single u) σ b
  ∙ replace-cong _ _ (λ i → fin-cases
    (λ i → replace σ (single u i) ≡ substitute (liftSubstitution σ i) (replace σ u))
    i refl (λ j → sym (substitute-shift (σ j) (replace σ u)))) b
  ∙ sym (replace-compose (liftSubstitution σ) (single (replace σ u)) b)

step-rename : (ρ : Fin m → Fin n) {t u : E.Shape m}
  → Step t u → Step (rename ρ t) (rename ρ u)
step-rename ρ (pi-left s) = pi-left (step-rename ρ s)
step-rename ρ (pi-right s) = pi-right (step-rename (liftRenaming ρ) s)
step-rename ρ (lam-left s) = lam-left (step-rename ρ s)
step-rename ρ (lam-right s) = lam-right (step-rename (liftRenaming ρ) s)
step-rename ρ (app-left s) = app-left (step-rename ρ s)
step-rename ρ (app-right s) = app-right (step-rename ρ s)
step-rename ρ (beta {A} {b} {u}) = subst
  (Step (app (lam (rename ρ A) (rename (liftRenaming ρ) b)) (rename ρ u)))
  (sym (rename-substitute ρ b u)) beta

step-replace : (σ : Fin m → E.Shape n) {t u : E.Shape m}
  → Step t u → Step (replace σ t) (replace σ u)
step-replace σ (pi-left s) = pi-left (step-replace σ s)
step-replace σ (pi-right s) = pi-right (step-replace (liftSubstitution σ) s)
step-replace σ (lam-left s) = lam-left (step-replace σ s)
step-replace σ (lam-right s) = lam-right (step-replace (liftSubstitution σ) s)
step-replace σ (app-left s) = app-left (step-replace σ s)
step-replace σ (app-right s) = app-right (step-replace σ s)
step-replace σ (beta {A} {b} {u}) = subst
  (Step (app (lam (replace σ A) (replace (liftSubstitution σ) b)) (replace σ u)))
  (sym (replace-substitute σ b u)) beta

equality-rename : (ρ : Fin m → Fin n) {t u : E.Shape m}
  → E.Equal t u → E.Equal (rename ρ t) (rename ρ u)
equality-rename ρ E.reflexivity = E.reflexivity
equality-rename ρ (E.step p) = E.step (step-rename ρ p)
equality-rename ρ (E.symmetry p) = E.symmetry (equality-rename ρ p)
equality-rename ρ (E.transitivity p q) = E.transitivity (equality-rename ρ p) (equality-rename ρ q)
equality-replace : (σ : Fin m → E.Shape n) {t u : E.Shape m}
  → E.Equal t u → E.Equal (replace σ t) (replace σ u)
equality-replace σ E.reflexivity = E.reflexivity
equality-replace σ (E.step p) = E.step (step-replace σ p)
equality-replace σ (E.symmetry p) = E.symmetry (equality-replace σ p)
equality-replace σ (E.transitivity p q) = E.transitivity (equality-replace σ p) (equality-replace σ q)

StrictRen : E.Context m → E.Context n → (Fin m → Fin n) → Set
StrictRen Γ Δ ρ = (i : Fin _) → rename ρ (E.lookup Γ i) ≡ E.lookup Δ (ρ i)
strict-lift : {Γ : E.Context m} {Δ : E.Context n} {ρ : Fin m → Fin n}
  → StrictRen Γ Δ ρ → (A : E.Shape m)
  → StrictRen (E.extend Γ A) (E.extend Δ (rename ρ A)) (liftRenaming ρ)
strict-lift {Γ = Γ} {Δ} {ρ} h A i = fin-cases
  (λ i → rename (liftRenaming ρ) (E.lookup (E.extend Γ A) i)
    ≡ E.lookup (E.extend Δ (rename ρ A)) (liftRenaming ρ i)) i
  (rename-shift ρ A) (λ j → rename-shift ρ (E.lookup Γ j) ∙ cong shift (h j))

rename-typing : {Γ : E.Context m} {Δ : E.Context n} {ρ : Fin m → Fin n} {t T : E.Shape m}
  → StrictRen Γ Δ ρ → E.Typing Γ t T → E.Typing Δ (rename ρ t) (rename ρ T)
rename-typing h (E.universe r) = E.universe r
rename-typing {Γ = Γ} {Δ} h (E.product p q) = E.product (rename-typing h p) (rename-typing (strict-lift {Γ = Γ} {Δ} h _) q)
rename-typing {Δ = Δ} {ρ} h (E.free i) = subst (E.Typing Δ (var (ρ i))) (sym (h i)) (E.free (ρ i))
rename-typing {Γ = Γ} {Δ} h (E.function p q) = E.function (rename-typing h p) (rename-typing (strict-lift {Γ = Γ} {Δ} h _) q)
rename-typing {Δ = Δ} {ρ} h (E.application {x = x} {B = B} p q) =
  subst (E.Typing Δ _) (sym (rename-substitute ρ B x)) (E.application (rename-typing h p) (rename-typing h q))
rename-typing h (E.conversion p q e) = E.conversion (rename-typing h p) (rename-typing h q) (equality-rename _ e)

weakening : {Γ : E.Context n} {A t T : E.Shape n}
  → E.Typing Γ t T → E.Typing (E.extend Γ A) (shift t) (shift T)
weakening = rename-typing (λ i → refl)

Pointwise = Finite.Pointwise
lift : {Γ : E.Context m} {Δ : E.Context n} {σ : Fin m → E.Shape n}
  → Pointwise Δ Γ σ → (A : E.Shape m)
  → Pointwise (E.extend Δ (replace σ A)) (E.extend Γ A) (liftSubstitution σ)
lift {Γ = Γ} {Δ} {σ} h A i = fin-cases
  (λ i → E.Typing (E.extend Δ (replace σ A)) (liftSubstitution σ i)
    (replace (liftSubstitution σ) (E.lookup (E.extend Γ A) i))) i
  (subst (E.Typing (E.extend Δ (replace σ A)) (var fzero))
    (sym (replace-shift σ A)) (E.free fzero))
  (λ j → subst (E.Typing (E.extend Δ (replace σ A)) (shift (σ j)))
    (sym (replace-shift σ (E.lookup Γ j))) (weakening (h j)))

action : {Γ : E.Context m} {Δ : E.Context n} {σ : Fin m → E.Shape n} {t T : E.Shape m}
  → Pointwise Δ Γ σ → E.Typing Γ t T → E.Typing Δ (replace σ t) (replace σ T)
action h (E.universe r) = E.universe r
action {Γ = Γ} {Δ} h (E.product p q) = E.product (action h p) (action (lift {Γ = Γ} {Δ} h _) q)
action h (E.free i) = h i
action {Γ = Γ} {Δ} h (E.function p q) = E.function (action h p) (action (lift {Γ = Γ} {Δ} h _) q)
action {Δ = Δ} {σ} h (E.application {x = x} {B = B} p q) =
  subst (E.Typing Δ _) (sym (replace-substitute σ B x)) (E.application (action h p) (action h q))
action h (E.conversion p q e) = E.conversion (action h p) (action h q) (equality-replace _ e)

pointwise : {Γ : E.Context n} {Δ : E.Context m} {σ : E.Images n m}
  → E.Substitution Γ Δ σ → Pointwise Γ Δ (E.at σ)
pointwise E.nil ()
pointwise {Γ = Γ} (E.cons {Δ = Δ} {A = A} {σ = σ} {t = t} p q) i = fin-cases
  (λ i → E.Typing Γ (E.at (E.cons t σ) i)
    (replace (E.at (E.cons t σ)) (E.lookup (E.extend Δ A) i))) i
  (subst (E.Typing Γ t) (sym (replace-rename fsuc (E.at (E.cons t σ)) A)) q)
  (λ j → subst (E.Typing Γ (E.at σ j))
    (sym (replace-rename fsuc (E.at (E.cons t σ)) (E.lookup Δ j))) (pointwise p j))

map : (Fin m → E.Shape n) → E.Images m l → E.Images n l
map σ E.nil = E.nil
map σ (E.cons t τ) = E.cons (replace σ t) (map σ τ)
lookup-map : (σ : Fin m → E.Shape n) (τ : E.Images m l) (i : Fin l)
  → E.at (map σ τ) i ≡ replace σ (E.at τ i)
lookup-map σ E.nil ()
lookup-map σ (E.cons t τ) i = fin-cases
  (λ i → E.at (map σ (E.cons t τ)) i ≡ replace σ (E.at (E.cons t τ) i))
  i refl (lookup-map σ τ)

composition : {Γ : E.Context l} {Δ : E.Context m} {Θ : E.Context n}
  {σ : E.Images m l} {τ : E.Images n m}
  → E.Substitution Δ Γ σ → E.Substitution Θ Δ τ
  → E.Substitution Θ Γ (map (E.at τ) σ)
composition E.nil q = E.nil
composition {Θ = Θ} {τ = τ} (E.cons {A = A} {σ = σ} {t = t} p pt) q = E.cons
  (composition p q)
  (subst (E.Typing Θ (replace (E.at τ) t))
    (replace-compose (E.at σ) (E.at τ) A
      ∙ replace-cong (λ i → replace (E.at τ) (E.at σ i)) (E.at (map (E.at τ) σ))
        (λ i → sym (lookup-map (E.at τ) σ i)) A)
    (action (pointwise q) pt))
