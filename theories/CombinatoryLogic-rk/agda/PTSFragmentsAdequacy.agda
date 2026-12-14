{-# OPTIONS --cubical --safe --guardedness #-}
module PTSFragmentsAdequacy where

-- The graded carriers inherit original PTS soundness and equality reflection
-- from the actual direct normal presentation. Coverage computes a grade;
-- it is not a uniform internally quantified all-grade evaluator.
open import PTSPrelude
open import Cubical.Data.Nat.Order using (_≤_)
open import PTSFragments
import PTSNormal as P
import PTSNormalAdequacy as A
import NativeTyping as Native
import BoundedReduction as Raw
import CumulativeRestriction as R
private variable g h n r : Nat

native : (Γ : Con g) → Native.Context (P.length (readCon Γ))
native Γ = A.native (readCon Γ)
wellformed : (Γ : Con g) → Native.WellFormed (native Γ)
wellformed Γ = A.wellformed (readCon Γ)
read-type : {Γ : Con g} → Ty Γ r → Native.Term (P.length (readCon Γ))
read-type T = A.read-type (R.value T)
read : {Γ : Con g} → Tm Γ → Native.Term (P.length (readCon Γ))
read t = A.read (R.value t)
sorted : {Γ : Con g} (T : Ty Γ r) → Native.Typ (native Γ) (read-type {Γ = Γ} T) (Raw.U r)
sorted T = A.sorted (R.value T)
typed : {Γ : Con g} (t : Tm Γ)
  → Native.Typ (native Γ) (read {Γ = Γ} t) (read-type {Γ = Γ} (snd (tyOf {Γ = Γ} t)))
typed t = A.typed (R.value t)

read-include : {Γ : Con g} (p : g ≤ h) (t : Tm Γ)
  → read {Γ = includeCon p Γ} (includeTm {Γ = Γ} p t) ≡ read {Γ = Γ} t
read-include p t = refl
read-type-include : {Γ : Con g} (p : g ≤ h) (T : Ty Γ r)
  → read-type {Γ = includeCon p Γ} (includeTy {Γ = Γ} p T) ≡ read-type {Γ = Γ} T
read-type-include p T = refl

beta-complete : (Γ : Con g) (t u : Tm Γ)
  → Native.Beta (read {Γ = Γ} t) (read {Γ = Γ} u) → t ≡ u
beta-complete Γ t u e = Values.read-injective Γ
  (A.beta-complete (readCon Γ) (R.value t) (R.value u) e)
beta-reflect : {Γ : Con g} {t u : Tm Γ}
  → t ≡ u → Native.Beta (read {Γ = Γ} t) (read {Γ = Γ} u)
beta-reflect e = A.beta-reflect (cong R.value e)

module Original {n : Nat} {Γ : Native.Context n} (wf : Native.WellFormed Γ) where
  private module Q = A.Original wf
  grade : (t : Native.Term n) {T : Native.Term n} → Native.Typ Γ t T → Nat
  grade t ht = valueGrade Q.context (Q.quote-term t ht)
  context : (t : Native.Term n) {T : Native.Term n} (ht : Native.Typ Γ t T) → Con (grade t ht)
  context t ht = valueContext Q.context (Q.quote-term t ht)
  quote-term : (t : Native.Term n) {T : Native.Term n} (ht : Native.Typ Γ t T) → Tm (context t ht)
  quote-term t ht = coverTm Q.context (Q.quote-term t ht)
  quote-exact : (t : Native.Term n) {T : Native.Term n} (ht : Native.Typ Γ t T)
    → R.value (quote-term t ht) ≡ Q.quote-term t ht
  quote-exact t ht = refl
  beta-complete-at-source : {t u T U : Native.Term n}
    (ht : Native.Typ Γ t T) (hu : Native.Typ Γ u U)
    → Native.Beta t u → R.value (quote-term t ht) ≡ R.value (quote-term u hu)
  beta-complete-at-source = Q.complete
  beta-reflect-at-source : {t u T U : Native.Term n}
    (ht : Native.Typ Γ t T) (hu : Native.Typ Γ u U)
    → R.value (quote-term t ht) ≡ R.value (quote-term u hu) → Native.Beta t u
  beta-reflect-at-source = Q.reflect
