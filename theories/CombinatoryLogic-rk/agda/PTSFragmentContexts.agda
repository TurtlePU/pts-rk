{-# OPTIONS --cubical --safe --guardedness #-}
module PTSFragmentContexts where

-- Every bounded context, including its scope, is represented exactly once.
-- The finite raw telescope list is filtered by the original context check.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (isProp)
open import Cubical.Foundations.HLevels using (isPropΣ)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Nat.Order using (_≤_; ≤Dec; isProp≤)
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import FiniteSubtypeEnumeration using (Enumeration; cardinality; decode; encode; decode-encode; encode-decode)
import FiniteSubtypeEnumeration as Finite
import FiniteCoveredEnumeration as Filter
import FragmentFiniteLists as Lists
import FragmentTelescopeEnumeration as Codes
import FragmentTelescopeDiscrete as Equality
import CombinatoryNormalContextData as Data
import CombinatoryNormalContexts as Context
import CombinatoryCheckedNormal as K
import CombinatoryGeneratedNormal as G
import CombinatoryGeneratedEquivalence as E
import CumulativeRestriction as R
import PTSFragments as F
import PTSFragmentMeasure as M
open import PTSFragmentFibre using (module Acceptance)

RawContext : Set
RawContext = Σ Nat Data.Telescope

module At (g : Nat) where
  Accepted : RawContext → Set
  Accepted (n , Γ) = Σ (M.telescope Γ ≤ g) (λ _ → Acceptance.Success (Context.check Γ))
  accepted-prop : (Γ : RawContext) → isProp (Accepted Γ)
  accepted-prop (n , Γ) = isPropΣ isProp≤ (λ _ → Acceptance.proposition (Context.check Γ))
  accepted? : (Γ : RawContext) → Dec (Accepted Γ)
  accepted? (n , Γ) with ≤Dec (M.telescope Γ) g | Acceptance.decision (Context.check Γ)
  ... | no not | _ = no (λ p → not (fst p))
  ... | yes p | no not = no (λ q → not (snd q))
  ... | yes p | yes q = yes (p , q)
  covers : (Γ : RawContext) → Accepted Γ → Γ Lists.∈ Codes.contexts g
  covers (n , Γ) p = Codes.context-covers Γ (fst p)
  accepted-enumeration : Enumeration (Σ RawContext Accepted)
  accepted-enumeration = Filter.from-list (Codes.contexts g) Equality.discrete
    Accepted accepted-prop accepted? covers

  checked-accepts : {n : Nat} (Γ : K.Con n)
    → Acceptance.Success (Context.check (K.Con.telescope Γ))
  checked-accepts (K.context Γ known) = Acceptance.known (Context.check Γ) known
  to-accepted : F.Con g → Σ RawContext Accepted
  to-accepted Γ = (fst (F.readCon Γ) , G.Con.telescope (snd (F.readCon Γ))) ,
    R.bound Γ , checked-accepts (E.context (snd (F.readCon Γ)))
  from-accepted : Σ RawContext Accepted → F.Con g
  from-accepted ((n , Γ) , bound , known) = R.bounded
    (n , E.from-context (K.context Γ (Acceptance.certificate (Context.check Γ) known))) bound
  from-to : (Γ : F.Con g) → from-accepted (to-accepted Γ) ≡ Γ
  from-to Γ = refl
  to-from : (Γ : Σ RawContext Accepted) → to-accepted (from-accepted Γ) ≡ Γ
  to-from (Γ , p) = Σ≡Prop accepted-prop refl
  enumeration : Enumeration (F.Con g)
  enumeration = Finite.enumeration (cardinality accepted-enumeration)
    (λ i → from-accepted (decode accepted-enumeration i))
    (λ Γ → encode accepted-enumeration (to-accepted Γ))
    (λ Γ → cong from-accepted (decode-encode accepted-enumeration (to-accepted Γ)) ∙ from-to Γ)
    (λ i → cong (encode accepted-enumeration) (to-from (decode accepted-enumeration i))
      ∙ encode-decode accepted-enumeration i)
