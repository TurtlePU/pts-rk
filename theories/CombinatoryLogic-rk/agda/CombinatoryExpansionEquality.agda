{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryExpansionEquality where

-- Congruence inside the independent finite equality calculus. Substitution
-- may change both its subject and every image; no native typing is used.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import BoundedReduction as R
import CombinatoryExpansionTyping as E
import CombinatoryExpansionActions as Action
private variable m n : Nat

congruence : (f : E.Shape m → E.Shape n)
  → (∀ {t u} → R.Step t u → R.Step (f t) (f u))
  → ∀ {t u} → E.Equal t u → E.Equal (f t) (f u)
congruence f step E.reflexivity = E.reflexivity
congruence f step (E.step p) = E.step (step p)
congruence f step (E.symmetry p) = E.symmetry (congruence f step p)
congruence f step (E.transitivity p q) =
  E.transitivity (congruence f step p) (congruence f step q)

product : {A C : E.Shape n} {B D : E.Shape (suc n)}
  → E.Equal A C → E.Equal B D → E.Equal (R.pi A B) (R.pi C D)
product {C = C} {B} p q = E.transitivity
  (congruence (λ A → R.pi A B) R.pi-left p)
  (congruence (R.pi C) R.pi-right q)

function : {A C : E.Shape n} {b d : E.Shape (suc n)}
  → E.Equal A C → E.Equal b d → E.Equal (R.lam A b) (R.lam C d)
function {C = C} {b} p q = E.transitivity
  (congruence (λ A → R.lam A b) R.lam-left p)
  (congruence (R.lam C) R.lam-right q)

application : {f g x y : E.Shape n}
  → E.Equal f g → E.Equal x y → E.Equal (R.app f x) (R.app g y)
application {g = g} {x} p q = E.transitivity
  (congruence (λ f → R.app f x) R.app-left p)
  (congruence (R.app g) R.app-right q)

lift-images : {σ τ : Fin m → E.Shape n}
  → (∀ i → E.Equal (σ i) (τ i))
  → ∀ i → E.Equal (R.liftSubstitution σ i) (R.liftSubstitution τ i)
lift-images {σ = σ} {τ} e i = R.caseFin-rel E.Equal i
  (R.var fzero) (λ j → R.shift (σ j))
  (R.var fzero) (λ j → R.shift (τ j)) E.reflexivity
  (λ j → Action.equality-rename fsuc (e j))

replace-images : (σ τ : Fin m → E.Shape n)
  → (∀ i → E.Equal (σ i) (τ i)) → (t : E.Shape m)
  → E.Equal (R.replace σ t) (R.replace τ t)
replace-images σ τ e (R.U r) = E.reflexivity
replace-images σ τ e (R.var i) = e i
replace-images σ τ e (R.pi A B) = product (replace-images σ τ e A)
  (replace-images (R.liftSubstitution σ) (R.liftSubstitution τ) (lift-images e) B)
replace-images σ τ e (R.lam A b) = function (replace-images σ τ e A)
  (replace-images (R.liftSubstitution σ) (R.liftSubstitution τ) (lift-images e) b)
replace-images σ τ e (R.app f x) = application
  (replace-images σ τ e f) (replace-images σ τ e x)

replace-congruence : {σ τ : Fin m → E.Shape n} {t u : E.Shape m}
  → (∀ i → E.Equal (σ i) (τ i)) → E.Equal t u
  → E.Equal (R.replace σ t) (R.replace τ u)
replace-congruence {σ = σ} {τ} {u = u} e p =
  E.transitivity (Action.equality-replace σ p) (replace-images σ τ e u)

substitute-congruence : {b d : E.Shape (suc n)} {x y : E.Shape n}
  → E.Equal b d → E.Equal x y → E.Equal (R.substitute b x) (R.substitute d y)
substitute-congruence {x = x} {y} p q = replace-congruence
  (λ i → R.caseFin-rel E.Equal i x R.var y R.var q (λ j → E.reflexivity)) p
