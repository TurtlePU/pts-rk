{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryStrictComparison where

-- Computational equality witnesses for discrete syntax. Positive comparison
-- computes by ordinary constructor matching; no axiom, K rule or unsafe
-- transport is used. Conversion to a cubical path is proved below.
open import PTSPrelude
open import Agda.Builtin.Equality public renaming (_≡_ to _≡ᵇ_; refl to reflᵇ)
open import Cubical.Data.Maybe using (Maybe; just; nothing)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import CatalogueStages as Stage
open import FiniteSyntax using (Fin; fzero; fsuc)

Compare : Set → Set
Compare X = (x y : X) → Maybe (x ≡ᵇ y)

Self : {X : Set} → Compare X → Set
Self c = ∀ x → c x x ≡ just reflᵇ

path : {X : Set} {x y : X} → x ≡ᵇ y → x ≡ y
path reflᵇ = refl

congᵇ : {X Y : Set} (f : X → Y) {x y : X} → x ≡ᵇ y → f x ≡ᵇ f y
congᵇ f reflᵇ = reflᵇ

symᵇ : {X : Set} {x y : X} → x ≡ᵇ y → y ≡ᵇ x
symᵇ reflᵇ = reflᵇ

transᵇ : {X : Set} {x y z : X} → x ≡ᵇ y → y ≡ᵇ z → x ≡ᵇ z
transᵇ reflᵇ q = q

map : {X Y : Set} (f : X → Y) {x y : X} → Maybe (x ≡ᵇ y) → Maybe (f x ≡ᵇ f y)
map f nothing = nothing
map f (just reflᵇ) = just reflᵇ

nat : Compare Nat
nat zero zero = just reflᵇ
nat zero (suc y) = nothing
nat (suc x) zero = nothing
nat (suc x) (suc y) = map suc (nat x y)

nat-self : Self nat
nat-self zero = refl
nat-self (suc x) = cong (map suc) (nat-self x)

fin : ∀ {n} → Compare (Fin n)
fin {zero} ()
fin {suc n} x y = Stage.fin-cases (λ x → Maybe (x ≡ᵇ y)) x
  (Stage.fin-cases (λ y → Maybe (fzero ≡ᵇ y)) y (just reflᵇ) (λ _ → nothing))
  (λ x′ → Stage.fin-cases (λ y → Maybe (fsuc x′ ≡ᵇ y)) y nothing
    (λ y′ → map fsuc (fin x′ y′)))

fin-self : ∀ {n} → Self (fin {n})
fin-self fzero = refl
fin-self (fsuc x) = cong (map fsuc) (fin-self x)

sum : {X Y : Set} → Compare X → Compare Y → Compare (X ⊎ Y)
sum cx cy (inl x) (inl y) = map inl (cx x y)
sum cx cy (inl x) (inr y) = nothing
sum cx cy (inr x) (inl y) = nothing
sum cx cy (inr x) (inr y) = map inr (cy x y)

sum-self : {X Y : Set} {cx : Compare X} {cy : Compare Y}
  → Self cx → Self cy → Self (sum cx cy)
sum-self sx sy (inl x) = cong (map inl) (sx x)
sum-self sx sy (inr y) = cong (map inr) (sy y)

private
  sigma-at : {X : Set} {Y : X → Set} → (∀ x → Compare (Y x))
    → (x : X) (u : Y x) (y : X) (v : Y y) → Maybe (x ≡ᵇ y) → Maybe ((x , u) ≡ᵇ (y , v))
  sigma-at cy x u y v nothing = nothing
  sigma-at cy x u .x v (just reflᵇ) = map (λ z → x , z) (cy x u v)

sigma : {X : Set} {Y : X → Set} → Compare X → (∀ x → Compare (Y x)) → Compare (Σ X Y)
sigma cx cy (x , u) (y , v) = sigma-at cy x u y v (cx x y)

sigma-self : {X : Set} {Y : X → Set} {cx : Compare X} {cy : ∀ x → Compare (Y x)}
  → Self cx → (∀ x → Self (cy x)) → Self (sigma cx cy)
sigma-self {cy = cy} sx sy (x , u) = cong (sigma-at cy x u x u) (sx x)
  ∙ cong (map (λ z → x , z)) (sy x u)

private
  retract-at : {X Y : Set} (encode : X → Y) (decode : Y → X)
    → (∀ x → decode (encode x) ≡ᵇ x)
    → (x y : X) → Maybe (encode x ≡ᵇ encode y) → Maybe (x ≡ᵇ y)
  retract-at encode decode law x y nothing = nothing
  retract-at encode decode law x y (just p) =
    just (transᵇ (symᵇ (law x)) (transᵇ (congᵇ decode p) (law y)))

  retract-identity : {X : Set} {x y : X} (p : x ≡ᵇ y)
    → transᵇ (symᵇ p) (transᵇ reflᵇ p) ≡ reflᵇ
  retract-identity reflᵇ = refl

retract : {X Y : Set} (encode : X → Y) (decode : Y → X)
  → (∀ x → decode (encode x) ≡ᵇ x) → Compare Y → Compare X
retract encode decode law cy x y = retract-at encode decode law x y (cy (encode x) (encode y))

retract-self : {X Y : Set} (encode : X → Y) (decode : Y → X)
  (law : ∀ x → decode (encode x) ≡ᵇ x) {cy : Compare Y}
  → Self cy → Self (retract encode decode law cy)
retract-self encode decode law sy x = cong (retract-at encode decode law x x) (sy (encode x))
  ∙ cong just (retract-identity (law x))

record Comparison (X : Set) : Set where
  constructor comparison
  field
    compare : Compare X
    self : Self compare

naturals : Comparison Nat
naturals = comparison nat nat-self
finite : ∀ {n} → Comparison (Fin n)
finite = comparison fin fin-self

sums : {X Y : Set} → Comparison X → Comparison Y → Comparison (X ⊎ Y)
sums (comparison cx sx) (comparison cy sy) = comparison (sum cx cy)
  (sum-self {cx = cx} {cy = cy} sx sy)

sigmas : {X : Set} {Y : X → Set} → Comparison X → (∀ x → Comparison (Y x)) → Comparison (Σ X Y)
sigmas (comparison cx sx) cy = comparison (sigma cx (λ x → Comparison.compare (cy x)))
  (sigma-self {cx = cx} {cy = λ x → Comparison.compare (cy x)} sx (λ x → Comparison.self (cy x)))

retraction : {X Y : Set} (encode : X → Y) (decode : Y → X)
  → (∀ x → decode (encode x) ≡ᵇ x) → Comparison Y → Comparison X
retraction encode decode law (comparison cy sy) = comparison (retract encode decode law cy)
  (retract-self encode decode law {cy = cy} sy)
