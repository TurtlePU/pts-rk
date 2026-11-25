{-# OPTIONS --cubical --safe --guardedness #-}
module NominalFixedContextExtension where

open import PTSPrelude
open import Cubical.Foundations.Prelude using (isProp)
open import Cubical.Data.Nat using (isSetℕ)
open import Cubical.Data.Sigma using (Σ≡Prop)
import NominalOperations as N
import NominalContextExtension as E

Extension : Nat → Set
Extension r = Σ N.Con (λ Γ → N.Ty Γ r)

forget : {r : Nat} → Extension r → E.Extension
forget {r} (Γ , A) = Γ , r , A

private
  reorder : E.Extension → Σ Nat Extension
  reorder (Γ , r , A) = r , Γ , A

  forget-injective : {r : Nat} {x y : Extension r} → forget x ≡ forget y → x ≡ y
  forget-injective {r} {x} {y} p = subst
    (λ q → PathP (λ i → Extension (q i)) x y)
    (isSetℕ r r (λ i → fst (reorder (p i))) refl)
    (λ i → snd (reorder (p i)))

extend : {r : Nat} → Extension r → N.Con
extend x = E.extend (forget x)

extend-injective : {r : Nat} {x y : Extension r} → extend x ≡ extend y → x ≡ y
extend-injective p = forget-injective (E.extend-injective p)

extension-fibre-isProp : (r : Nat) (Γ : N.Con)
  → isProp (Σ (Extension r) (λ e → extend e ≡ Γ))
extension-fibre-isProp r Γ (x , p) (y , q) = Σ≡Prop
  (λ e → N.con-isSet (extend e) Γ) (extend-injective (p ∙ sym q))

Fibre : Nat → N.Con → Set
Fibre r Γ = Σ N.Con (λ Δ → Σ (N.Ty Δ r) (λ A → N.ext Δ A ≡ Γ))

fibre-isProp : (r : Nat) (Γ : N.Con) → isProp (Fibre r Γ)
fibre-isProp r Γ (Δ , A , p) (Θ , B , q) = cong reassociate
  (extension-fibre-isProp r Γ ((Δ , A) , p) ((Θ , B) , q))
  where
  reassociate : Σ (Extension r) (λ e → extend e ≡ Γ) → Fibre r Γ
  reassociate ((Δ , A) , p) = Δ , A , p
