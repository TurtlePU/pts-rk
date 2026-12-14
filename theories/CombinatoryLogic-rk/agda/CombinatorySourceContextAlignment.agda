{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatorySourceContextAlignment where

-- Every actual source context path aligns the displayed variable environment.
-- This uses the source-only constructor view, never native completeness.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (fromPathP; toPathP)
open import Cubical.Data.Unit using (Unit; tt)
open import FiniteSyntax using (Fin)
import StrongCombinatory as Q
import AnnotatedCombinatorySource as A
import CombinatoryRealizedAlgebra as R
import CombinatoryContextView as View
import CombinatoryContextAlignment as Alignment
import CombinatoryStrongRepresentation as Rep
private module S = A.CatalogueSource

scope : ∀ {n} (Ω : S.Context n) → View.length (S.world Ω) ≡ n
scope S.empty = refl
scope (S.extend Ω r D v rd p) = cong suc (scope Ω)
length : ∀ {n m} (Ω : S.Context n) (Ψ : S.Context m) → S.world Ω ≡ S.world Ψ → n ≡ m
length Ω Ψ p = sym (scope Ω) ∙ cong View.length p ∙ scope Ψ

Data : Nat → Set
Data zero = Unit
Data (suc n) = Σ (S.Context n) (λ Ω → Σ Nat (λ r → Σ (S.Code n) (R.Type Ω r)))
data-of : ∀ {n} → S.Context n → Data n
data-of S.empty = tt
data-of (S.extend Ω r D v rd p) = Ω , r , D , R.type v rd p
from-data : {n : Nat} → Data n → S.Context n
from-data {zero} d = S.empty
from-data {suc n} (Ω , r , D , A) = R.extend A
exact : ∀ {n} (Ω : S.Context n) → from-data (data-of Ω) ≡ Ω
exact S.empty = refl
exact (S.extend Ω r D v rd p) = refl

extend : ∀ {n a b} {Ω Ψ : S.Context n} {D F : S.Code n}
  (p : Alignment.Related Ω Ψ) (A : R.Type Ω a D) (B : R.Type Ψ b F)
  → PathP (λ i → Q.RankedTy (Alignment.Related.world p i)) (a , R.decode A) (b , R.decode B)
  → Alignment.Related (R.extend A) (R.extend B)
extend {n} {a} {b} {Ω} {Ψ} {D} {F} p A B q =
  let worlds = λ i → Q.ext (Alignment.Related.world p i) (snd (q i))
  in Alignment.related worlds
    (toPathP (cong (subst (λ Γ → Fin (suc n) → Q.Tm Γ) worlds)
        (Rep.environment-extension Ω a D (R.Type.value A) (R.Type.realizes A) (R.Type.sorted A))
      ∙ fromPathP (λ i → Q.extendEnv (Alignment.Related.variables p i) (snd (q i)))
      ∙ sym (Rep.environment-extension Ψ b F (R.Type.value B) (R.Type.realizes B) (R.Type.sorted B))))

aligned : ∀ {n} (Ω Ψ : S.Context n) → S.world Ω ≡ S.world Ψ → Alignment.Related Ω Ψ
aligned {zero} Ω Ψ p = transport (λ i → Alignment.Related (exact Ω i) (exact Ψ i)) Alignment.empty
aligned {suc n} Ω Ψ p =
  let left = data-of Ω
      right = data-of Ψ
      Γ = fst left
      Δ = fst right
      A = snd (snd (snd left))
      B = snd (snd (snd right))
      endpoint = cong S.world (exact Ω) ∙ p ∙ sym (cong S.world (exact Ψ))
      declaration = View.extension (R.decode A) (R.decode B) endpoint
      parent-path = cong fst declaration
      parents = aligned Γ Δ parent-path
      compatible = Q.setCon (S.world Γ) (S.world Δ) parent-path (Alignment.Related.world parents)
      declarations = subst (λ q → PathP (λ i → Q.RankedTy (q i))
          (fst (snd left) , R.decode A) (fst (snd right) , R.decode B))
        compatible (λ i → snd (declaration i))
  in transport (λ i → Alignment.Related (exact Ω i) (exact Ψ i)) (extend parents A B declarations)

ranked : ∀ {n a b} {Ω Ψ : S.Context n} {D F : S.Code n}
  (p : Alignment.Related Ω Ψ) (A : R.Type Ω a D) (B : R.Type Ψ b F)
  → _≡_ {A = View.Declaration} (S.world Ω , a , R.decode A) (S.world Ψ , b , R.decode B)
  → (a , R.decode (Alignment.type p A)) ≡ (b , R.decode B)
ranked {a = a} {b} {Ω} {Ψ} p A B e =
  let base = cong fst e
      compatible = Q.setCon (S.world Ω) (S.world Ψ) base (Alignment.Related.world p)
      declarations = subst (λ q → PathP (λ i → Q.RankedTy (q i))
        (a , R.decode A) (b , R.decode B)) compatible (λ i → snd (e i))
  in sym (fromPathP (λ i → a , Alignment.decode p A i)) ∙ fromPathP declarations
