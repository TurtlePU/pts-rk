{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCodeComparison where

-- Decidable literal equality includes every rank, family and catalogue
-- parameter. This is a syntax comparison, never native beta conversion.
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Unit using (Unit; tt)
import CombinatoryAnnotatedCode as A
import CatalogueBasis as Basis
import CatalogueStages as Stage

import CombinatoryStrictComparison as D
open D using (_≡ᵇ_; reflᵇ)
open import Cubical.Data.Maybe using (Maybe; just; nothing)

private
  pair : {X Y : Set} → D.Comparison X → D.Comparison Y → D.Comparison (X × Y)
  pair cx cy = D.sigmas cx (λ _ → cy)
  quadruple : D.Comparison (Nat × Nat × Nat × Nat)
  quadruple = pair D.naturals (pair D.naturals (pair D.naturals D.naturals))

  basis-code : Basis.Atom → Nat × Nat × Nat × Nat
  basis-code (Basis.K a b) = 0 , a , b , 0
  basis-code (Basis.P a b) = 1 , a , b , 0
  basis-code (Basis.S a b c) = 2 , a , b , c
  basis-code (Basis.I1 a) = 3 , a , 0 , 0
  basis-code (Basis.I6 a b) = 4 , a , b , 0
  basis-code (Basis.I7 a b) = 5 , a , b , 0
  basis-code (Basis.P3 a b c) = 6 , a , b , c

  basis-decode : Nat × Nat × Nat × Nat → Basis.Atom
  basis-decode (0 , a , b , c) = Basis.K a b
  basis-decode (1 , a , b , c) = Basis.P a b
  basis-decode (2 , a , b , c) = Basis.S a b c
  basis-decode (3 , a , b , c) = Basis.I1 a
  basis-decode (4 , a , b , c) = Basis.I6 a b
  basis-decode (5 , a , b , c) = Basis.I7 a b
  basis-decode (suc (suc (suc (suc (suc (suc k))))) , a , b , c) = Basis.P3 a b c

  basis-retract : (h : Basis.Atom) → basis-decode (basis-code h) ≡ᵇ h
  basis-retract (Basis.K a b) = reflᵇ
  basis-retract (Basis.P a b) = reflᵇ
  basis-retract (Basis.S a b c) = reflᵇ
  basis-retract (Basis.I1 a) = reflᵇ
  basis-retract (Basis.I6 a b) = reflᵇ
  basis-retract (Basis.I7 a b) = reflᵇ
  basis-retract (Basis.P3 a b c) = reflᵇ

basis : D.Comparison Basis.Atom
basis = D.retraction basis-code basis-decode basis-retract quadruple

private
  StagePayload : Basis.Atom → Set
  StagePayload h = Fin (suc (Stage.arity h)) ⊎
    ((Σ (Fin (suc (Stage.arity h))) (λ k → Fin (suc (Stage.index k)) × Nat)) ⊎
     (Σ (Fin (Stage.arity h)) (λ j → Fin (suc (Stage.index j)))))

  stage-code : Stage.Scheme → Σ Basis.Atom StagePayload
  stage-code (Stage.full h k) = h , inl k
  stage-code (Stage.sort-tail h k e r) = h , inr (inl (k , e , r))
  stage-code (Stage.domain-prefix h j e) = h , inr (inr (j , e))

  stage-decode : Σ Basis.Atom StagePayload → Stage.Scheme
  stage-decode (h , inl k) = Stage.full h k
  stage-decode (h , inr (inl (k , e , r))) = Stage.sort-tail h k e r
  stage-decode (h , inr (inr (j , e))) = Stage.domain-prefix h j e

  stage-retract : (s : Stage.Scheme) → stage-decode (stage-code s) ≡ᵇ s
  stage-retract (Stage.full h k) = reflᵇ
  stage-retract (Stage.sort-tail h k e r) = reflᵇ
  stage-retract (Stage.domain-prefix h j e) = reflᵇ

  payload : (h : Basis.Atom) → D.Comparison (StagePayload h)
  payload h = D.sums D.finite
    (D.sums (D.sigmas D.finite (λ _ → pair D.finite D.naturals)) (D.sigmas D.finite (λ _ → D.finite)))

stage : D.Comparison Stage.Scheme
stage = D.retraction stage-code stage-decode stage-retract (D.sigmas basis payload)

private
  skp-code : A.SKP → Nat × Nat × Nat × Nat
  skp-code (A.K a b) = 0 , a , b , 0
  skp-code (A.P a b) = 1 , a , b , 0
  skp-code (A.S a b c) = 2 , a , b , c

  skp-decode : Nat × Nat × Nat × Nat → A.SKP
  skp-decode (0 , a , b , c) = A.K a b
  skp-decode (1 , a , b , c) = A.P a b
  skp-decode (suc (suc k) , a , b , c) = A.S a b c

  skp-retract : (h : A.SKP) → skp-decode (skp-code h) ≡ᵇ h
  skp-retract (A.K a b) = reflᵇ
  skp-retract (A.P a b) = reflᵇ
  skp-retract (A.S a b c) = reflᵇ

  AtomPayload : Set
  AtomPayload = A.SKP ⊎ (Basis.Atom ⊎ (Stage.Scheme ⊎ (Nat × Nat × Nat × Nat)))

  atom-code : A.CatalogueAtom → AtomPayload
  atom-code (A.base h) = inl h
  atom-code (A.classifier h) = inr (inl h)
  atom-code (A.stage s) = inr (inr (inl s))
  atom-code (A.I1 a) = inr (inr (inr (0 , a , 0 , 0)))
  atom-code (A.I6 a b) = inr (inr (inr (1 , a , b , 0)))
  atom-code (A.I7 a b) = inr (inr (inr (2 , a , b , 0)))
  atom-code (A.P3 a b c) = inr (inr (inr (3 , a , b , c)))

  atom-decode : AtomPayload → A.CatalogueAtom
  atom-decode (inl h) = A.base h
  atom-decode (inr (inl h)) = A.classifier h
  atom-decode (inr (inr (inl s))) = A.stage s
  atom-decode (inr (inr (inr (0 , a , b , c)))) = A.I1 a
  atom-decode (inr (inr (inr (1 , a , b , c)))) = A.I6 a b
  atom-decode (inr (inr (inr (2 , a , b , c)))) = A.I7 a b
  atom-decode (inr (inr (inr (suc (suc (suc k)) , a , b , c)))) = A.P3 a b c

  atom-retract : (h : A.CatalogueAtom) → atom-decode (atom-code h) ≡ᵇ h
  atom-retract (A.base h) = reflᵇ
  atom-retract (A.classifier h) = reflᵇ
  atom-retract (A.stage s) = reflᵇ
  atom-retract (A.I1 a) = reflᵇ
  atom-retract (A.I6 a b) = reflᵇ
  atom-retract (A.I7 a b) = reflᵇ
  atom-retract (A.P3 a b c) = reflᵇ

atom : D.Comparison A.CatalogueAtom
atom = D.retraction atom-code atom-decode atom-retract
  (D.sums (D.retraction skp-code skp-decode skp-retract quadruple)
    (D.sums basis (D.sums stage quadruple)))

private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

private
  application : {a b a′ b′ : Nat} {D E f x D′ E′ f′ x′ : T.Code n}
    → Maybe (a ≡ᵇ a′) → Maybe (b ≡ᵇ b′) → Maybe (D ≡ᵇ D′) → Maybe (E ≡ᵇ E′)
    → Maybe (f ≡ᵇ f′) → Maybe (x ≡ᵇ x′)
    → Maybe (T.application a b D E f x ≡ᵇ T.application a′ b′ D′ E′ f′ x′)
  application nothing q r s t u = nothing
  application (just reflᵇ) nothing r s t u = nothing
  application (just reflᵇ) (just reflᵇ) nothing s t u = nothing
  application (just reflᵇ) (just reflᵇ) (just reflᵇ) nothing t u = nothing
  application (just reflᵇ) (just reflᵇ) (just reflᵇ) (just reflᵇ) nothing u = nothing
  application (just reflᵇ) (just reflᵇ) (just reflᵇ) (just reflᵇ) (just reflᵇ) nothing = nothing
  application (just reflᵇ) (just reflᵇ) (just reflᵇ) (just reflᵇ) (just reflᵇ) (just reflᵇ) = just reflᵇ

compare : D.Compare (T.Code n)
compare (T.universe i) (T.universe j) = D.map T.universe (D.nat i j)
compare (T.atom h) (T.atom k) = D.map T.atom (D.Comparison.compare atom h k)
compare (T.var i) (T.var j) = D.map T.var (D.fin i j)
compare (T.application a b D E f x) (T.application a′ b′ D′ E′ f′ x′) =
  application (D.nat a a′) (D.nat b b′) (compare D D′) (compare E E′) (compare f f′) (compare x x′)
compare (T.universe i) (T.atom l) = nothing
compare (T.universe i) (T.var m) = nothing
compare (T.universe i) (T.application a′ b′ D′ E′ f′ x′) = nothing
compare (T.atom h) (T.universe k) = nothing
compare (T.atom h) (T.var m) = nothing
compare (T.atom h) (T.application a′ b′ D′ E′ f′ x′) = nothing
compare (T.var j) (T.universe k) = nothing
compare (T.var j) (T.atom l) = nothing
compare (T.var j) (T.application a′ b′ D′ E′ f′ x′) = nothing
compare (T.application a b D E f x) (T.universe k) = nothing
compare (T.application a b D E f x) (T.atom l) = nothing
compare (T.application a b D E f x) (T.var m) = nothing

self : D.Self (compare {n})
self (T.universe i) = cong (D.map T.universe) (D.nat-self i)
self (T.atom h) = cong (D.map T.atom) (D.Comparison.self atom h)
self (T.var i) = cong (D.map T.var) (D.fin-self i)
self (T.application a b D E f x) = λ i → application
  (D.nat-self a i) (D.nat-self b i) (self D i) (self E i) (self f i) (self x i)
