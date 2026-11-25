{-# OPTIONS --cubical --safe --guardedness #-}
module PTSFragmentsLaws where

open import PTSPrelude
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl; ≤-trans; isProp≤)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import PTSFragments
import PTSNormal as P
import CombinatoryGeneratedNormal as G
import CumulativeRestriction as R
private variable g h k r : Nat

open Contexts public using () renaming
  (include-identity to context-identity; include-compose to context-compose;
   include-injective to context-injective)

type-identity : {Γ : Con g} (A : Ty Γ r) → includeTy {Γ = Γ} ≤-refl A ≡ A
type-identity A = refl
type-compose : {Γ : Con g} (p : g ≤ h) (q : h ≤ k) (A : Ty Γ r)
  → includeTy {Γ = includeCon p Γ} q (includeTy {Γ = Γ} p A)
    ≡ includeTy {Γ = Γ} (≤-trans p q) A
type-compose p q A = refl
type-injective : {Γ : Con g} (p : g ≤ h) {A B : Ty Γ r}
  → includeTy {Γ = Γ} p A ≡ includeTy {Γ = Γ} p B → A ≡ B
type-injective {Γ = Γ} p e = Types.read-injective Γ _ (cong R.value e)

term-identity : {Γ : Con g} (t : Tm Γ) → includeTm {Γ = Γ} ≤-refl t ≡ t
term-identity t = refl
term-compose : {Γ : Con g} (p : g ≤ h) (q : h ≤ k) (t : Tm Γ)
  → includeTm {Γ = includeCon p Γ} q (includeTm {Γ = Γ} p t)
    ≡ includeTm {Γ = Γ} (≤-trans p q) t
term-compose p q t = refl
term-injective : {Γ : Con g} (p : g ≤ h) {t u : Tm Γ}
  → includeTm {Γ = Γ} p t ≡ includeTm {Γ = Γ} p u → t ≡ u
term-injective {Γ = Γ} p e = Values.read-injective Γ (cong R.value e)

at-identity : {Γ : Con g} {A : Ty Γ r} (t : TmAt Γ A)
  → includeAt {Γ = Γ} {A = A} ≤-refl t ≡ t
at-identity t = refl
at-compose : {Γ : Con g} {A : Ty Γ r} (p : g ≤ h) (q : h ≤ k) (t : TmAt Γ A)
  → includeAt {Γ = includeCon p Γ} {A = includeTy {Γ = Γ} p A} q
      (includeAt {Γ = Γ} {A = A} p t)
    ≡ includeAt {Γ = Γ} {A = A} (≤-trans p q) t
at-compose p q t = refl

sub-identity : {Γ Δ : Con g} (σ : Sub Γ Δ)
  → includeSub {Γ = Γ} {Δ = Δ} ≤-refl σ ≡ σ
sub-identity σ = refl
sub-compose : {Γ Δ : Con g} (p : g ≤ h) (q : h ≤ k) (σ : Sub Γ Δ)
  → includeSub {Γ = includeCon p Γ} {Δ = includeCon p Δ} q
      (includeSub {Γ = Γ} {Δ = Δ} p σ)
    ≡ includeSub {Γ = Γ} {Δ = Δ} (≤-trans p q) σ
sub-compose p q σ = refl
sub-injective : {Γ Δ : Con g} (p : g ≤ h) {σ τ : Sub Γ Δ}
  → includeSub {Γ = Γ} {Δ = Δ} p σ ≡ includeSub {Γ = Γ} {Δ = Δ} p τ → σ ≡ τ
sub-injective {Γ = Γ} {Δ = Δ} p e = Substitutions.read-injective Γ Δ (cong R.value e)

classifier-preserved : {Γ : Con g} (p : g ≤ h) (t : Tm Γ)
  → tyOf {Γ = includeCon p Γ} (includeTm {Γ = Γ} p t)
    ≡ (fst (tyOf {Γ = Γ} t) , includeTy {Γ = Γ} p (snd (tyOf {Γ = Γ} t)))
classifier-preserved p t = refl

embed-preserved : {Γ : Con g} (p : g ≤ h) (A : Ty Γ r) (t : TmAt Γ A)
  → includeTm {Γ = Γ} p (embed {Γ = Γ} A t)
    ≡ embed {Γ = includeCon p Γ} (includeTy {Γ = Γ} p A)
      (includeAt {Γ = Γ} {A = A} p t)
embed-preserved p A t = refl

type-covered : (Γ : P.Con) (A : P.Ty Γ r) → R.value (coverTy Γ A) ≡ A
type-covered Γ A = refl
term-covered : (Γ : P.Con) (t : P.Tm Γ) → R.value (coverTm Γ t) ≡ t
term-covered Γ t = refl
sub-covered : (Γ Δ : P.Con) (σ : P.Sub Γ Δ) → R.value (coverSub Γ Δ σ) ≡ σ
sub-covered Γ Δ σ = refl
