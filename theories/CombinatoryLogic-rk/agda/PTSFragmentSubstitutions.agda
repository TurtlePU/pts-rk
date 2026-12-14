{-# OPTIONS --cubical --safe --guardedness #-}
module PTSFragmentSubstitutions where

-- Exact finite dependent substitutions between fixed bounded contexts.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (isProp)
open import Cubical.Foundations.HLevels using (isPropΣ)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Nat.Order using (_≤_; ≤Dec; isProp≤; ≤-trans)
open import Cubical.Data.FinData.Properties using (∀Dec)
open import Cubical.Relation.Nullary using (Dec; yes; no; Discrete)
open import FiniteSyntax using (Fin; fzero; fsuc)
open import NativeRanks using (max-left; max-right)
open import FiniteSubtypeEnumeration using (Enumeration; cardinality; decode; encode; decode-encode; encode-decode; cases)
import FiniteSubtypeEnumeration as Finite
import FiniteCoveredEnumeration as Filter
import FragmentFiniteLists as Lists
import FragmentCodeEnumeration as Codes
import CombinatoryCodeDiscrete as Equality
import CombinatoryAnnotatedCode as Syntax
import CombinatoryCodePayload as Payload
import CombinatoryCheckedSubstitutions as K
import CombinatoryGeneratedSubstitutions as G
import CombinatoryGeneratedEquivalence as E
import CombinatoryGeneratedSubstitutionEquivalence as SE
import CumulativeRestriction as R
import PTSNormal as P
import PTSFragments as F
import PTSFragmentMeasure as M
open import PTSFragmentFibre using (module Acceptance)
private module T = Syntax.Syntax Syntax.CatalogueAtom

images-bound : {n : Nat} (m : Nat) (σ : Fin m → T.Code n) (i : Fin m)
  → Payload.size (σ i) ≤ M.images σ
images-bound zero σ ()
images-bound (suc m) σ i = cases (λ i → Payload.size (σ i) ≤ M.images σ) i
  (max-left _ _) (λ j → ≤-trans (images-bound m (λ k → σ (fsuc k)) j) (max-right _ _))

module At {g : Nat} (Γ Δ : F.Con g) where
  private
    n = P.length (F.readCon Γ)
    m = P.length (F.readCon Δ)
    checkedΓ = E.context (snd (F.readCon Γ))
    checkedΔ = E.context (snd (F.readCon Δ))
  Data : Set
  Data = Fin m → T.Code n
  Accepted : Data → Set
  Accepted σ = Σ (M.images σ ≤ g) (λ _ → Acceptance.Success (K.check checkedΓ checkedΔ σ))
  accepted-prop : (σ : Data) → isProp (Accepted σ)
  accepted-prop σ = isPropΣ isProp≤ (λ _ → Acceptance.proposition (K.check checkedΓ checkedΔ σ))
  accepted? : (σ : Data) → Dec (Accepted σ)
  accepted? σ with ≤Dec (M.images σ) g | Acceptance.decision (K.check checkedΓ checkedΔ σ)
  ... | no not | _ = no (λ p → not (fst p))
  ... | yes p | no not = no (λ q → not (snd q))
  ... | yes p | yes q = yes (p , q)
  equality : Discrete Data
  equality σ τ with ∀Dec (λ i → σ i ≡ τ i) (λ i → Equality.discrete (σ i) (τ i))
  ... | inl p = yes (funExt p)
  ... | inr (i , not) = no (λ p → not (cong (λ σ → σ i) p))
  candidates : Lists.List Data
  candidates = Lists.functions m (Codes.codes n g)
  covers : (σ : Data) → Accepted σ → σ Lists.∈ candidates
  covers σ p = Lists.function m (Codes.codes n g) σ
    (λ i → Codes.covers (σ i) (≤-trans (images-bound m σ i) (fst p)))
  accepted-enumeration : Enumeration (Σ Data Accepted)
  accepted-enumeration = Filter.from-list candidates equality Accepted accepted-prop accepted? covers

  checked-accepts : (σ : K.Sub checkedΓ checkedΔ)
    → Acceptance.Success (K.check checkedΓ checkedΔ (K.Sub.images σ))
  checked-accepts (K.substitution σ known) = Acceptance.known (K.check checkedΓ checkedΔ σ) known
  to-accepted : F.Sub Γ Δ → Σ Data Accepted
  to-accepted σ = G.Sub.images (F.readSub {Γ = Γ} {Δ = Δ} σ) , R.bound σ ,
    checked-accepts (SE.substitution {Γ = snd (F.readCon Γ)} {Δ = snd (F.readCon Δ)}
      (F.readSub {Γ = Γ} {Δ = Δ} σ))
  from-accepted : Σ Data Accepted → F.Sub Γ Δ
  from-accepted (σ , bound , known) = R.bounded
    (SE.from-substitution {Γ = checkedΓ} {Δ = checkedΔ}
      (K.substitution σ (Acceptance.certificate (K.check checkedΓ checkedΔ σ) known))) bound
  from-to : (σ : F.Sub Γ Δ) → from-accepted (to-accepted σ) ≡ σ
  from-to σ = refl
  to-from : (σ : Σ Data Accepted) → to-accepted (from-accepted σ) ≡ σ
  to-from (σ , p) = Σ≡Prop accepted-prop refl
  enumeration : Enumeration (F.Sub Γ Δ)
  enumeration = Finite.enumeration (cardinality accepted-enumeration)
    (λ i → from-accepted (decode accepted-enumeration i))
    (λ σ → encode accepted-enumeration (to-accepted σ))
    (λ σ → cong from-accepted (decode-encode accepted-enumeration (to-accepted σ)) ∙ from-to σ)
    (λ i → cong (encode accepted-enumeration) (to-from (decode accepted-enumeration i))
      ∙ encode-decode accepted-enumeration i)
