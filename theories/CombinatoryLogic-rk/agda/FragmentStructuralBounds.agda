{-# OPTIONS --cubical --safe --guardedness #-}
module FragmentStructuralBounds where

-- Input-only envelopes for products, compiled functions, and simultaneous
-- hereditary reindexing. Complete finite telescopes keep the computed
-- substitution rank budget and all declaration annotations in the input.
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma.Base using (_×_)
open import FragmentFiniteLists
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as Bracket
import CombinatoryCanonicalAtoms as Atom
import CombinatoryNormalContextData as Context
import CombinatoryMetadataHereditary as H
import CombinatoryPrefixReannotation as Prefix
import CombinatoryCodeHeight as Height
import FragmentCodeBounds as Bound
import FragmentCodeEnumeration as CodeEnum
import FragmentTelescopeEnumeration as TelEnum
import FragmentOperationBounds as Op
private module Code = A.Syntax A.CatalogueAtom
private variable n m l g : Nat

record BuildInput (n : Nat) : Set where
  constructor build-input
  field
    context : Context.Telescope n
    domain-rank family-rank : Nat
    domain : Code.Code n
    family subject : Code.Code (suc n)

build-inputs : (n g : Nat) → List (BuildInput n)
build-inputs n g = bind (TelEnum.telescopes n g) λ Γ →
  bind (numbers g) λ a → bind (numbers g) λ b →
  bind (CodeEnum.codes n g) λ D → bind (CodeEnum.codes (suc n) g) λ B →
  map (build-input Γ a b D B) (CodeEnum.codes (suc n) g)

build-output : BuildInput n → Nat
build-output (build-input Γ a b D B t) = max
  (Bound.measure (Atom.product (Context.declarations Γ) a b D B))
  (Bound.measure (Bracket.compile-fixed (Context.declarations Γ) a D t))

build-envelope : Nat → Nat
build-envelope g = max (suc g)
  (maximum (λ n → maximum build-output (build-inputs n g)) (numbers g))

constructor-grade : Nat → Nat
constructor-grade = Op.cumulative build-envelope

constructor-monotone : {g h : Nat} → g ≤ h → constructor-grade g ≤ constructor-grade h
constructor-monotone = Op.cumulative-monotone build-envelope

constructor-includes : (g : Nat) → suc g ≤ constructor-grade g
constructor-includes g = ≤-trans (Height.max-left (suc g) (maximum (λ n → maximum build-output (build-inputs n g)) (numbers g)))
  (Op.cumulative-includes build-envelope g)

constructor-bound : (Γ : Context.Telescope n) (a b : Nat)
  (D : Code.Code n) (B t : Code.Code (suc n))
  → Bound.telescope-measure Γ ≤ g → a ≤ g → b ≤ g
  → Bound.measure D ≤ g → Bound.measure B ≤ g → Bound.measure t ≤ g
  → (Bound.measure (Atom.product (Context.declarations Γ) a b D B) ≤ constructor-grade g) ×
    ((Bound.measure (Bracket.compile-fixed (Context.declarations Γ) a D t) ≤ constructor-grade g) ×
    ((max (suc a) b ≤ constructor-grade g) × (Bound.telescope-measure Γ ≤ constructor-grade g)))
constructor-bound {n = n} {g = g} Γ a b D B t pΓ pa pb pD pB pt =
  ≤-trans (Height.max-left product-size function-size) output , ≤-trans (Height.max-right product-size function-size) output ,
  ≤-trans (Height.max-least (suc-≤-suc pa) (≤-trans pb ≤-sucℕ)) (constructor-includes g) ,
  ≤-trans (≤-trans pΓ ≤-sucℕ) (constructor-includes g)
  where
  product-size = Bound.measure (Atom.product (Context.declarations Γ) a b D B)
  function-size = Bound.measure (Bracket.compile-fixed (Context.declarations Γ) a D t)
  member : build-input Γ a b D B t ∈ build-inputs n g
  member = bound _ (TelEnum.covers Γ pΓ)
    (bound _ (number g a pa) (bound _ (number g b pb)
      (bound _ (CodeEnum.covers D pD) (bound _ (CodeEnum.covers B pB)
        (mapped (build-input Γ a b D B) (CodeEnum.covers t pt))))))
  output : build-output (build-input Γ a b D B t) ≤ constructor-grade g
  output = ≤-trans (maximum-bound build-output member)
    (≤-trans (maximum-bound (λ n → maximum build-output (build-inputs n g))
      (number g n (≤-trans (Bound.telescope-scope Γ) pΓ)))
      (≤-trans (Height.max-right (suc g) _) (Op.cumulative-includes build-envelope g)))

-- This is definitionally the pure data function used by both checked and
-- independently generated normal substitutions; no certificate is evaluated.
reindex : Context.Telescope n → Context.Telescope m
  → (Fin m → Code.Code n) → Code.Code m → Code.Code n
reindex Γ Δ σ t = Prefix.extract (Code.universe zero)
  (H.hereditary (Context.budget Δ) (Context.declarations Γ) σ t)

record ActionInput (n m : Nat) : Set where
  constructor action-input
  field
    target : Context.Telescope n
    source : Context.Telescope m
    images : Fin m → Code.Code n
    subject : Code.Code m

action-inputs : (n m g : Nat) → List (ActionInput n m)
action-inputs n m g = bind (TelEnum.telescopes n g) λ Γ →
  bind (TelEnum.telescopes m g) λ Δ → bind (TelEnum.images m n g) λ σ →
  map (action-input Γ Δ σ) (CodeEnum.codes m g)

action-output : ActionInput n m → Nat
action-output (action-input Γ Δ σ t) = Bound.measure (reindex Γ Δ σ t)

action-envelope : Nat → Nat
action-envelope g = max g (maximum (λ n → maximum (λ m →
  maximum action-output (action-inputs n m g)) (numbers g)) (numbers g))

reindex-grade : Nat → Nat
reindex-grade = Op.cumulative action-envelope

reindex-monotone : {g h : Nat} → g ≤ h → reindex-grade g ≤ reindex-grade h
reindex-monotone = Op.cumulative-monotone action-envelope

reindex-includes : (g : Nat) → g ≤ reindex-grade g
reindex-includes g = ≤-trans (Height.max-left g _) (Op.cumulative-includes action-envelope g)

reindex-bound : (Γ : Context.Telescope n) (Δ : Context.Telescope m)
  (σ : Fin m → Code.Code n) (t : Code.Code m)
  → Bound.telescope-measure Γ ≤ g → Bound.telescope-measure Δ ≤ g
  → (∀ i → Bound.measure (σ i) ≤ g) → Bound.measure t ≤ g
  → Bound.measure (reindex Γ Δ σ t) ≤ reindex-grade g
reindex-bound {n = n} {m = m} {g = g} Γ Δ σ t pΓ pΔ pσ pt =
  ≤-trans (maximum-bound action-output member)
    (≤-trans (maximum-bound (λ m → maximum action-output (action-inputs n m g))
      (number g m (≤-trans (Bound.telescope-scope Δ) pΔ)))
      (≤-trans (maximum-bound (λ n → maximum (λ m → maximum action-output (action-inputs n m g)) (numbers g))
        (number g n (≤-trans (Bound.telescope-scope Γ) pΓ)))
        (≤-trans (Height.max-right g _) (Op.cumulative-includes action-envelope g))))
  where
  member : action-input Γ Δ σ t ∈ action-inputs n m g
  member = bound _ (TelEnum.covers Γ pΓ) (bound _ (TelEnum.covers Δ pΔ)
    (bound _ (TelEnum.images-cover σ pσ) (mapped (action-input Γ Δ σ) (CodeEnum.covers t pt))))

composition-bound : (Γ : Context.Telescope n) (Δ : Context.Telescope m)
  (σ : Fin l → Code.Code m) (τ : Fin m → Code.Code n)
  → Bound.telescope-measure Γ ≤ g → Bound.telescope-measure Δ ≤ g
  → (∀ i → Bound.measure (σ i) ≤ g) → (∀ i → Bound.measure (τ i) ≤ g)
  → TelEnum.image-measure (λ i → reindex Γ Δ τ (σ i)) ≤ reindex-grade g
composition-bound Γ Δ σ τ pΓ pΔ pσ pτ = TelEnum.image-bound _ λ i →
  reindex-bound Γ Δ τ (σ i) pΓ pΔ pτ (pσ i)

budget-bound : (Γ : Context.Telescope n) → Context.budget Γ ≤ Bound.telescope-measure Γ
budget-bound Context.empty = ≤-refl
budget-bound (Context.extend Γ r D) = Height.max-least (Bound.telescope-rank Γ r D)
  (≤-trans (budget-bound Γ) (Bound.telescope-parent Γ r D))
