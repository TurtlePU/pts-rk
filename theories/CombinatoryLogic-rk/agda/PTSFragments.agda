{-# OPTIONS --cubical --safe --guardedness #-}
module PTSFragments where

-- Principal cumulative restrictions of the ACTUAL direct normal model.
-- Grade inclusions retain subjects, classifiers, contexts and substitutions.
-- Operations with growing output grades are provided separately.
open import PTSPrelude
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl; ≤-trans; suc-≤-suc; zero-≤)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import NativeRanks using (max-left; max-right; max-least)
import PTSNormal as P
import CombinatoryGeneratedNormal as G
import CumulativeRestriction as R
import PTSFragmentMeasure as M
private variable g h k r : Nat

module Contexts = R.Restrict M.context
Con : Nat → Set
Con = Contexts.Carrier
readCon : Con g → P.Con
readCon = R.value

module Types {g : Nat} (Γ : Con g) (r : Nat) = R.Restrict (M.type {Γ = readCon Γ} {r = r})
Ty : Con g → Nat → Set
Ty {g} Γ r = Types.Carrier Γ r g
readTy : {Γ : Con g} → Ty Γ r → P.Ty (readCon Γ) r
readTy = R.value

module Values {g : Nat} (Γ : Con g) = R.Restrict (M.value {Γ = readCon Γ})
Tm : Con g → Set
Tm {g} Γ = Values.Carrier Γ g
readTm : {Γ : Con g} → Tm Γ → P.Tm (readCon Γ)
readTm = R.value

module Terms {g : Nat} (Γ : Con g) {r : Nat} (A : Ty Γ r) =
  R.Restrict (M.term {Γ = readCon Γ} {r = r} {A = R.value A})
TmAt : (Γ : Con g) → Ty Γ r → Set
TmAt {g} Γ A = Terms.Carrier Γ A g
readAt : {Γ : Con g} {A : Ty Γ r} → TmAt Γ A → P.TmAt (readCon Γ) (R.value A)
readAt = R.value

module Substitutions {g : Nat} (Γ Δ : Con g) = R.Restrict (M.substitution {Γ = readCon Γ} {Δ = readCon Δ})
Sub : Con g → Con g → Set
Sub {g} Γ Δ = Substitutions.Carrier Γ Δ g
readSub : {Γ Δ : Con g} → Sub Γ Δ → P.Sub (readCon Γ) (readCon Δ)
readSub = R.value

RankedTy : Con g → Set
RankedTy Γ = Σ Nat (Ty Γ)
tyOf : {Γ : Con g} → Tm Γ → RankedTy Γ
tyOf (R.bounded t bound) = G.Value.rank t , R.bounded (G.Value.type t) (≤-trans (max-left _ _) bound)

embed : {Γ : Con g} (A : Ty Γ r) → TmAt Γ A → Tm Γ
embed (R.bounded A pA) (R.bounded t pt) = R.bounded (P.embed A t) (max-least pA pt)
embed-type : {Γ : Con g} (A : Ty Γ r) (t : TmAt Γ A)
  → P.tyOf (R.value (embed {Γ = Γ} A t)) ≡ (r , R.value A)
embed-type A t = refl

includeCon : g ≤ h → Con g → Con h
includeCon = Contexts.include
includeTy : {Γ : Con g} (p : g ≤ h) → Ty Γ r → Ty (includeCon p Γ) r
includeTy p (R.bounded A q) = R.bounded A (≤-trans q p)
includeTm : {Γ : Con g} (p : g ≤ h) → Tm Γ → Tm (includeCon p Γ)
includeTm p (R.bounded t q) = R.bounded t (≤-trans q p)
includeAt : {Γ : Con g} {A : Ty Γ r} (p : g ≤ h)
  → TmAt Γ A → TmAt (includeCon p Γ) (includeTy {Γ = Γ} p A)
includeAt p (R.bounded t q) = R.bounded t (≤-trans q p)
includeSub : {Γ Δ : Con g} (p : g ≤ h)
  → Sub Γ Δ → Sub (includeCon p Γ) (includeCon p Δ)
includeSub p (R.bounded σ q) = R.bounded σ (≤-trans q p)

empty : Con g
empty = R.bounded P.ε zero-≤
extend : (Γ : Con g) → Ty Γ r → Con (suc g)
extend (R.bounded Γ pΓ) (R.bounded A pA) = R.bounded (P.ext Γ A) (suc-≤-suc (max-least pΓ pA))

-- Every original normal-model datum has a computed finite grade. Context
-- coverage and all fibre coverages preserve the original data by reduction.
coverCon : (Γ : P.Con) → Con (M.context Γ)
coverCon = Contexts.cover
typeGrade : (Γ : P.Con) → P.Ty Γ r → Nat
typeGrade Γ A = max (M.context Γ) (M.type A)
typeContext : (Γ : P.Con) (A : P.Ty Γ r) → Con (typeGrade Γ A)
typeContext Γ A = R.bounded Γ (max-left _ _)
coverTy : (Γ : P.Con) (A : P.Ty Γ r) → Ty (typeContext Γ A) r
coverTy Γ A = R.bounded A (max-right (M.context Γ) (M.type A))
valueGrade : (Γ : P.Con) → P.Tm Γ → Nat
valueGrade Γ t = max (M.context Γ) (M.value t)
valueContext : (Γ : P.Con) (t : P.Tm Γ) → Con (valueGrade Γ t)
valueContext Γ t = R.bounded Γ (max-left _ _)
coverTm : (Γ : P.Con) (t : P.Tm Γ) → Tm (valueContext Γ t)
coverTm Γ t = R.bounded t (max-right (M.context Γ) (M.value t))
substitutionGrade : (Γ Δ : P.Con) → P.Sub Γ Δ → Nat
substitutionGrade Γ Δ σ = max (max (M.context Γ) (M.context Δ)) (M.substitution σ)
substitutionSource : (Γ Δ : P.Con) (σ : P.Sub Γ Δ) → Con (substitutionGrade Γ Δ σ)
substitutionSource Γ Δ σ = R.bounded Γ (≤-trans (max-left _ _) (max-left _ _))
substitutionTarget : (Γ Δ : P.Con) (σ : P.Sub Γ Δ) → Con (substitutionGrade Γ Δ σ)
substitutionTarget Γ Δ σ = R.bounded Δ (≤-trans (max-right (M.context Γ) (M.context Δ))
  (max-left (max (M.context Γ) (M.context Δ)) (M.substitution σ)))
coverSub : (Γ Δ : P.Con) (σ : P.Sub Γ Δ)
  → Sub (substitutionSource Γ Δ σ) (substitutionTarget Γ Δ σ)
coverSub Γ Δ σ = R.bounded σ (max-right _ _)
