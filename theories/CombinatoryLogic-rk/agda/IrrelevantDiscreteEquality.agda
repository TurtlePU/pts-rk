{-# OPTIONS --cubical --safe --guardedness #-}
module IrrelevantDiscreteEquality where

open import Cubical.Foundations.Prelude
open import Cubical.Relation.Nullary using (Discrete; yes; no)
open import Cubical.Data.Empty using (⊥)

irrelevant-empty : ∀ {ℓ} {A : Type ℓ} → .⊥ → A
irrelevant-empty ()

recover-path : ∀ {ℓ} {A : Type ℓ} → Discrete A → {x y : A} → .(x ≡ y) → x ≡ y
recover-path decide {x} {y} p with decide x y
... | yes q = q
... | no nq = irrelevant-empty (nq p)

history : ∀ {ℓ} {A : Type ℓ} (decide : Discrete A) {x y : A}
  .(p q : x ≡ y) → recover-path decide p ≡ recover-path decide q
history decide p q = refl

agrees : ∀ {ℓ} {A : Type ℓ} (decide : Discrete A) → isSet A
  → {x y : A} (p : x ≡ y) → recover-path decide p ≡ p
agrees decide setA {x} {y} p = setA x y (recover-path decide p) p
