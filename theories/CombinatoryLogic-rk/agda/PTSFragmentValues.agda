{-# OPTIONS --cubical --safe --guardedness #-}
module PTSFragmentValues where

-- Exact heterogeneous values: the ordinal retains rank, classifier code
-- and subject code together. Membership is the existing dependent check.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (isProp)
open import Cubical.Foundations.HLevels using (isPropΣ)
open import Cubical.Data.Sigma using (Σ≡Prop; _×_; discreteΣ)
open import Cubical.Data.Nat.Properties using (discreteℕ)
open import Cubical.Data.Nat.Order using (_≤_; ≤Dec; isProp≤; ≤-trans)
open import Cubical.Relation.Nullary using (Dec; yes; no; Discrete)
open import NativeRanks using (max-left; max-right)
open import FiniteSubtypeEnumeration using (Enumeration; cardinality; decode; encode; decode-encode; encode-decode)
import FiniteSubtypeEnumeration as Finite
import FiniteCoveredEnumeration as Filter
import FragmentFiniteLists as Lists
import FragmentCodeEnumeration as Codes
import CombinatoryCodeDiscrete as Equality
import CombinatoryAnnotatedCode as Syntax
import CombinatoryCodePayload as Payload
import CombinatoryCheckedNormal as K
import CombinatoryCheckedValues as KV
import CombinatoryGeneratedNormal as G
import CombinatoryGeneratedEquivalence as E
import CombinatoryNormalCertificates as Cert
import CumulativeRestriction as R
import PTSNormal as P
import PTSFragments as F
open import PTSFragmentFibre using (module Acceptance; checked-accepts; checked-type-accepts)
private module T = Syntax.Syntax Syntax.CatalogueAtom

module At {g : Nat} (Γ : F.Con g) where
  private
    n = P.length (F.readCon Γ)
    checkedΓ = E.context (snd (F.readCon Γ))

  Data : Set
  Data = Nat × (T.Code n × T.Code n)
  weight : Data → Nat
  weight (r , A , t) = max (max r (Payload.size A)) (Payload.size t)
  TypeAccepted : Data → Set
  TypeAccepted (r , A , t) = Acceptance.Success
    (Cert.check-type (K.native checkedΓ) (K.scope checkedΓ) r A)
  classifier : (d : Data) → TypeAccepted d → K.Ty checkedΓ (fst d)
  classifier (r , A , t) known = K.type A (Acceptance.certificate
    (Cert.check-type (K.native checkedΓ) (K.scope checkedΓ) r A) known)
  TermAccepted : (d : Data) → TypeAccepted d → Set
  TermAccepted (r , A , t) known = Acceptance.Success (Cert.check-term (K.backend-type (classifier (r , A , t) known)) t)
  Accepted : Data → Set
  Accepted d = Σ (weight d ≤ g) (λ _ → Σ (TypeAccepted d) (TermAccepted d))
  accepted-prop : (d : Data) → isProp (Accepted d)
  accepted-prop (r , A , t) = isPropΣ isProp≤ (λ _ → isPropΣ
    (Acceptance.proposition (Cert.check-type (K.native checkedΓ) (K.scope checkedΓ) r A))
    (λ known → Acceptance.proposition (Cert.check-term (K.backend-type (classifier (r , A , t) known)) t)))

  term? : (d : Data) (known : TypeAccepted d) → Dec (TermAccepted d known)
  term? (r , A , t) known = Acceptance.decision
    (Cert.check-term (K.backend-type (classifier (r , A , t) known)) t)
  typed? : (d : Data) → Dec (Σ (TypeAccepted d) (TermAccepted d))
  typed? (r , A , t) with Acceptance.decision
    (Cert.check-type (K.native checkedΓ) (K.scope checkedΓ) r A)
  ... | no not = no (λ p → not (fst p))
  ... | yes known with term? (r , A , t) known
  ...   | no not = no (λ p → not (snd p))
  ...   | yes term = yes (known , term)
  accepted? : (d : Data) → Dec (Accepted d)
  accepted? d with ≤Dec (weight d) g | typed? d
  ... | no not | _ = no (λ p → not (fst p))
  ... | yes p | no not = no (λ q → not (snd q))
  ... | yes p | yes q = yes (p , q)

  candidates : Lists.List Data
  candidates = Lists.combine _,_ (Lists.numbers g)
    (Lists.combine _,_ (Codes.codes n g) (Codes.codes n g))
  covers : (d : Data) → Accepted d → d Lists.∈ candidates
  covers (r , A , t) p = Lists.combined _,_
    (Lists.number g r (≤-trans (max-left r (Payload.size A))
      (≤-trans (max-left (max r (Payload.size A)) (Payload.size t)) (fst p))))
    (Lists.combined _,_
      (Codes.covers A (≤-trans (max-right r (Payload.size A))
        (≤-trans (max-left (max r (Payload.size A)) (Payload.size t)) (fst p))))
      (Codes.covers t (≤-trans (max-right (max r (Payload.size A)) (Payload.size t)) (fst p))))
  equality : Discrete Data
  equality = discreteΣ discreteℕ (λ _ → discreteΣ Equality.discrete (λ _ → Equality.discrete))
  accepted-enumeration : Enumeration (Σ Data Accepted)
  accepted-enumeration = Filter.from-list candidates equality Accepted accepted-prop accepted? covers

  to-accepted : F.Tm Γ → Σ Data Accepted
  to-accepted v = (G.Value.rank w , G.Ty.code (G.Value.type w) , G.Tm.code (G.Value.term w)) ,
    R.bound v , checked-type-accepts (KV.Value.type k) , checked-accepts (KV.Value.term k)
    where
    w = F.readTm {Γ = Γ} v
    k = E.value {Γ = snd (F.readCon Γ)} w
  from-accepted : Σ Data Accepted → F.Tm Γ
  from-accepted ((r , A , t) , bound , known , term) = R.bounded
    (E.from-value {Γ = checkedΓ}
      (KV.value r (classifier (r , A , t) known)
        (K.term t (Acceptance.certificate (Cert.check-term (K.backend-type (classifier (r , A , t) known)) t) term)))) bound
  from-to : (v : F.Tm Γ) → from-accepted (to-accepted v) ≡ v
  from-to v = refl
  to-from : (d : Σ Data Accepted) → to-accepted (from-accepted d) ≡ d
  to-from (d , p) = Σ≡Prop accepted-prop refl

  enumeration : Enumeration (F.Tm Γ)
  enumeration = Finite.enumeration (cardinality accepted-enumeration)
    (λ i → from-accepted (decode accepted-enumeration i))
    (λ v → encode accepted-enumeration (to-accepted v))
    (λ v → cong from-accepted (decode-encode accepted-enumeration (to-accepted v)) ∙ from-to v)
    (λ i → cong (encode accepted-enumeration) (to-from (decode accepted-enumeration i))
      ∙ encode-decode accepted-enumeration i)
