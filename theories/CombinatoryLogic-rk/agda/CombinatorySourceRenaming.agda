{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatorySourceRenaming where
open import PTSPrelude
open import Cubical.Foundations.Prelude using (subst2)
open import FiniteSyntax using (Fin)
import DependentBracketImages as I
import CombinatorySourceEquality as Eq
private variable m n : Nat

replace-variables : (ρ : Fin m → Fin n) (t : I.Code m)
  → I.replace (λ i → I.var (ρ i)) t ≡ I.rename ρ t
replace-variables ρ (I.atom h) = refl
replace-variables ρ (I.identity-atom a) = refl
replace-variables ρ (I.i6 a b) = refl
replace-variables ρ (I.i7 a b) = refl
replace-variables ρ (I.p3 a b c) = refl
replace-variables ρ (I.classifier-atom h) = refl
replace-variables ρ (I.stage-atom s) = refl
replace-variables ρ (I.var i) = refl
replace-variables ρ (I._·_ f x) = cong₂ I._·_ (replace-variables ρ f) (replace-variables ρ x)

rename : (ρ : Fin m → Fin n) {t u : I.Code m} → Eq._≈_ t u → Eq._≈_ (I.rename ρ t) (I.rename ρ u)
rename ρ {t} {u} e = subst2 Eq._≈_ (replace-variables ρ t) (replace-variables ρ u)
  (Eq.substitution (λ i → I.var (ρ i)) (λ i → I.var (ρ i)) e (λ _ → Eq.refl≈))
