{-# OPTIONS --cubical --safe --guardedness #-}
module PTSFragmentFibre where

-- An exact finite ordinal for the actual bounded direct normal term fibre.
-- Membership is decided by the existing check, then converted back to the
-- independent generated carrier. No native typing premise or default term.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (isProp)
open import Cubical.Foundations.HLevels using (isPropΣ)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
open import Cubical.Data.Empty as Empty using (⊥; isProp⊥)
open import Cubical.Data.Maybe using (Maybe; just; nothing)
open import Cubical.Data.Nat.Order using (_≤_; ≤Dec; isProp≤)
open import NativeRanks using (max-right)
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import FiniteSubtypeEnumeration using (Enumeration; cardinality; decode; encode; decode-encode; encode-decode)
import FiniteSubtypeEnumeration as Finite
import FiniteCoveredEnumeration as Filter
import FragmentFiniteLists as Lists
import FragmentCodeEnumeration as Codes
import CombinatoryCodeDiscrete as Equality
import CombinatoryAnnotatedCode as Syntax
import CombinatoryCodePayload as Payload
import CombinatoryChecked as Check
import CombinatoryCheckedNormal as K
import CombinatoryGeneratedNormal as G
import CombinatoryGeneratedEquivalence as E
import CombinatoryNormalCertificates as Cert
import CombinatoryNormalAlgebra as N
import CumulativeRestriction as R
import PTSNormal as P
import PTSFragments as F
private module T = Syntax.Syntax Syntax.CatalogueAtom

module Acceptance {X : Set} where
  Success : Maybe X → Set
  Success nothing = ⊥
  Success (just x) = Unit
  proposition : (test : Maybe X) → isProp (Success test)
  proposition nothing = isProp⊥
  proposition (just x) = isPropUnit
  decision : (test : Maybe X) → Dec (Success test)
  decision nothing = no (λ p → p)
  decision (just x) = yes tt
  certificate : (test : Maybe X) → Success test → Check.Succeeds test
  certificate nothing p = Empty.rec p
  certificate (just x) p = Check.succeeds x
  known : (test : Maybe X) → .(Check.Succeeds test) → Success test
  known nothing ()
  known (just x) p = tt

checked-accepts : {n r : Nat} {Γ : K.Con n} {A : K.Ty Γ r} (t : K.Tm A)
  → Acceptance.Success (Cert.check-term (K.backend-type A) (K.Tm.code t))
checked-accepts {A = A} (K.term t known) = Acceptance.known (Cert.check-term (K.backend-type A) t) known

checked-type-accepts : {n r : Nat} {Γ : K.Con n} (A : K.Ty Γ r)
  → Acceptance.Success (Cert.check-type (K.native Γ) (K.scope Γ) r (K.Ty.code A))
checked-type-accepts {r = r} {Γ = Γ} (K.type A known) =
  Acceptance.known (Cert.check-type (K.native Γ) (K.scope Γ) r A) known

module At {g r : Nat} (Γ : F.Con g) (A : F.Ty Γ r) where
  private
    n = P.length (F.readCon Γ)
    checkedA = E.type {Γ = snd (F.readCon Γ)} (F.readTy {Γ = Γ} A)
    test : (t : T.Code n) → Maybe (N.TermEvidence (K.backend-type checkedA) t)
    test t = Cert.check-term (K.backend-type checkedA) t

  Accepted : T.Code n → Set
  Accepted t = Σ (Payload.size t ≤ g) (λ _ → Acceptance.Success (test t))

  accepted-prop : (t : T.Code n) → isProp (Accepted t)
  accepted-prop t = isPropΣ isProp≤ (λ _ → Acceptance.proposition (test t))
  accepted? : (t : T.Code n) → Dec (Accepted t)
  accepted? t with ≤Dec (Payload.size t) g | Acceptance.decision (test t)
  ... | no not | _ = no (λ p → not (fst p))
  ... | yes p | no not = no (λ q → not (snd q))
  ... | yes p | yes q = yes (p , q)

  cover : (t : T.Code n) → Accepted t → t Lists.∈ Codes.codes n g
  cover t p = Codes.covers t (fst p)

  accepted-enumeration : Enumeration (Σ (T.Code n) Accepted)
  accepted-enumeration = Filter.from-list (Codes.codes n g) Equality.discrete
    Accepted accepted-prop accepted? cover

  to-accepted : F.TmAt Γ A → Σ (T.Code n) Accepted
  to-accepted t = G.Tm.code (F.readAt {Γ = Γ} {A = A} t) , R.bound t ,
    checked-accepts (E.term {Γ = snd (F.readCon Γ)} {A = F.readTy {Γ = Γ} A}
      (F.readAt {Γ = Γ} {A = A} t))

  from-accepted : Σ (T.Code n) Accepted → F.TmAt Γ A
  from-accepted (t , bound , valid) = R.bounded
    (E.from-term {Γ = E.context (snd (F.readCon Γ))} {A = checkedA}
      (K.term t (Acceptance.certificate (test t) valid))) bound

  from-to : (t : F.TmAt Γ A) → from-accepted (to-accepted t) ≡ t
  from-to t = refl
  to-from : (x : Σ (T.Code n) Accepted) → to-accepted (from-accepted x) ≡ x
  to-from (t , p) = Σ≡Prop accepted-prop refl

  enumeration : Enumeration (F.TmAt Γ A)
  enumeration = Finite.enumeration (cardinality accepted-enumeration)
    (λ i → from-accepted (decode accepted-enumeration i))
    (λ t → encode accepted-enumeration (to-accepted t))
    (λ t → cong from-accepted (decode-encode accepted-enumeration (to-accepted t)) ∙ from-to t)
    (λ i → cong (encode accepted-enumeration) (to-from (decode accepted-enumeration i))
      ∙ encode-decode accepted-enumeration i)

module Types {g : Nat} (Γ : F.Con g) (r : Nat) where
  private
    n = P.length (F.readCon Γ)
    checkedΓ = E.context (snd (F.readCon Γ))
    test : (t : T.Code n) → Maybe (N.TypeEvidence (K.native checkedΓ) (K.scope checkedΓ) r t)
    test t = Cert.check-type (K.native checkedΓ) (K.scope checkedΓ) r t

  Accepted : T.Code n → Set
  Accepted t = Σ (max r (Payload.size t) ≤ g) (λ _ → Acceptance.Success (test t))
  accepted-prop : (t : T.Code n) → isProp (Accepted t)
  accepted-prop t = isPropΣ isProp≤ (λ _ → Acceptance.proposition (test t))
  accepted? : (t : T.Code n) → Dec (Accepted t)
  accepted? t with ≤Dec (max r (Payload.size t)) g | Acceptance.decision (test t)
  ... | no not | _ = no (λ p → not (fst p))
  ... | yes p | no not = no (λ q → not (snd q))
  ... | yes p | yes q = yes (p , q)

  cover : (t : T.Code n) → Accepted t → t Lists.∈ Codes.codes n g
  cover t p = Codes.covers t (Cubical.Data.Nat.Order.≤-trans (max-right r (Payload.size t)) (fst p))
  accepted-enumeration : Enumeration (Σ (T.Code n) Accepted)
  accepted-enumeration = Filter.from-list (Codes.codes n g) Equality.discrete
    Accepted accepted-prop accepted? cover

  to-accepted : F.Ty Γ r → Σ (T.Code n) Accepted
  to-accepted A = G.Ty.code (F.readTy {Γ = Γ} A) , R.bound A ,
    checked-type-accepts (E.type {Γ = snd (F.readCon Γ)} (F.readTy {Γ = Γ} A))
  from-accepted : Σ (T.Code n) Accepted → F.Ty Γ r
  from-accepted (A , bound , valid) = R.bounded
    (E.from-type {Γ = checkedΓ} (K.type A (Acceptance.certificate (test A) valid))) bound
  from-to : (A : F.Ty Γ r) → from-accepted (to-accepted A) ≡ A
  from-to A = refl
  to-from : (x : Σ (T.Code n) Accepted) → to-accepted (from-accepted x) ≡ x
  to-from (A , p) = Σ≡Prop accepted-prop refl

  enumeration : Enumeration (F.Ty Γ r)
  enumeration = Finite.enumeration (cardinality accepted-enumeration)
    (λ i → from-accepted (decode accepted-enumeration i))
    (λ A → encode accepted-enumeration (to-accepted A))
    (λ A → cong from-accepted (decode-encode accepted-enumeration (to-accepted A)) ∙ from-to A)
    (λ i → cong (encode accepted-enumeration) (to-from (decode accepted-enumeration i))
      ∙ encode-decode accepted-enumeration i)
