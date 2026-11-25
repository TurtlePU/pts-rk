{-# OPTIONS --cubical --safe --guardedness #-}
module FragmentTelescopeDiscrete where

-- A scope-recursive product view avoids matching two indexed telescopes.
open import PTSPrelude
open import Cubical.Relation.Nullary using (Discrete; yes; no)
open import Cubical.Data.Nat using (discreteℕ)
open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
open import Cubical.Data.Sigma using (_×_; discreteΣ)
import CombinatoryAnnotatedCode as A
import CombinatoryNormalContextData as Context
import CombinatoryCodeDiscrete as Code
private module T = A.Syntax A.CatalogueAtom

View : Nat → Set
View zero = Unit
View (suc n) = Context.Telescope n × (Nat × T.Code n)

unroll : ∀ {n} → Context.Telescope n → View n
unroll Context.empty = tt
unroll (Context.extend Γ r D) = Γ , r , D

roll : (n : Nat) → View n → Context.Telescope n
roll zero v = Context.empty
roll (suc n) (Γ , r , D) = Context.extend Γ r D

roll-unroll : ∀ {n} (Γ : Context.Telescope n) → roll n (unroll Γ) ≡ Γ
roll-unroll Context.empty = refl
roll-unroll (Context.extend Γ r D) = refl

private
  retract-discrete : {X Y : Set} (f : X → Y) (g : Y → X)
    → (∀ x → g (f x) ≡ x) → Discrete Y → Discrete X
  retract-discrete f g p d x y with d (f x) (f y)
  ... | yes q = yes (sym (p x) ∙ cong g q ∙ p y)
  ... | no nq = no (λ q → nq (cong f q))

scoped : (n : Nat) → Discrete (Context.Telescope n)
scoped zero = retract-discrete unroll (roll zero) roll-unroll (λ x y → yes (isPropUnit x y))
scoped (suc n) = retract-discrete unroll (roll (suc n)) roll-unroll
  (discreteΣ (scoped n) (λ _ → discreteΣ discreteℕ (λ _ → Code.discrete)))

discrete : Discrete (Σ Nat Context.Telescope)
discrete = discreteΣ discreteℕ scoped
