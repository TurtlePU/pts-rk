{-# OPTIONS --cubical --safe --guardedness #-}
module NormalizedNaturalModel where

-- A common natural-model interface for the proved native normal algebra.
-- Sub has the SAME direction as Combinatory.Sub. This is a semantic target,
-- not yet an interpretation of that QIIRT or a binder-free evaluator.
open import PTSPrelude
open import BoundedReduction hiding (app)
import NativeTyping as N
open import NativeTyping using (Typ; WellFormed; Beta; beta-refl; beta-sym; beta-trans)
open import NativeInversion using (uniqueness; beta-path)
open import NativePreservation using (type-stability)
open import NativeConfluence using (sort-injective)
open import NativeAlgebra using (replace-id; beta-replace)
open import NativeCertificates using (term-discrete)
import NativeBidirectional as Check
import NormalizedContexts as C
open import NormalizedContexts public using (Con; ε; ext; length; context)
open import NormalizedContextAdequacy public using (con-isSet)
import NormalizedInference as I
import NormalizedSubstitution as S
import NormalizedProducts as P
open import NormalizedFamilies
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Foundations.Isomorphism using (Iso; iso)
open import Cubical.Data.Empty using (⊥; isProp⊥; rec)
open import Cubical.Relation.Nullary using (Dec; yes; no; Discrete→isSet)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation as PT

private
  variable
    Γ Δ Θ Ξ : Con
    a b r : Nat

  recover : {A : Set} → Dec A → ∥ A ∥₁ → A
  recover (yes p) h = p
  recover (no bad) h = rec (PT.rec isProp⊥ bad h)

-- Decidability supplies a canonical witness; this is not a choice axiom.
wellformed : (Γ : Con) → WellFormed (context Γ)
wellformed Γ = recover (Check.wellformed? (context Γ)) (C.wellformed Γ)

-- BEGINNORMALMODEL
-- Con consists of normal dependent telescopes, decoded by context.
-- Sub Γ Δ replaces the variables of Δ by normal terms in Γ.
Sub : Con → Con → Set
Sub Γ Δ = S.SubNF (context Δ) (context Γ)

-- Ty Γ r is a normal type in Γ with original sort U r.
Ty : Con → Nat → Set
Ty Γ r = TyNF (context Γ) r

-- Tm Γ is a normal, merely typable subject; its type is computed.
Tm : Con → Set
Tm Γ = I.Tm (context Γ)

RankedTy : Con → Set
RankedTy Γ = Σ Nat (Ty Γ)

tyOf : {Γ : Con} → Tm Γ → RankedTy Γ
tyOf {Γ} t = I.rankOf (wellformed Γ) t , I.computed-type (wellformed Γ) t

TmAt : (Γ : Con) {r : Nat} → Ty Γ r → Set
TmAt Γ {r} A = Σ (Tm Γ) (λ t → tyOf {Γ} t ≡ (r , A))
-- ENDNORMALMODEL

rankedSet : isSet (RankedTy Γ)
rankedSet = isSetΣ isSetℕ (λ _ → nf-isSet)

private
  Code : Con → Set
  Code Γ = Nat × N.Term (length Γ)

  Evidence : (Γ : Con) → Code Γ → Set
  Evidence Γ (r , t) = Normal t × ∥ Typ (context Γ) t (U r) ∥₁

  ranked-view : RankedTy Γ → Σ (Code Γ) (Evidence Γ)
  ranked-view (r , A) = (r , term A) , normal A , typed A

  ranked-from : Σ (Code Γ) (Evidence Γ) → RankedTy Γ
  ranked-from ((r , t) , nt , ht) = r , normal-at t nt ht

ranked-path : {A B : RankedTy Γ}
  → (fst A , term (snd A)) ≡ (fst B , term (snd B)) → A ≡ B
ranked-path {Γ = Γ} {A} {B} p = cong (ranked-from {Γ = Γ})
  (Σ≡Prop (λ _ → isProp× normal-isProp squash₁)
    {u = ranked-view A} {v = ranked-view B} p)

embed : {A : Ty Γ r} → NfAt (context Γ) (term A) → Tm Γ
embed = I.from-normal

embed-type : (A : Ty Γ r) (t : NfAt (context Γ) (term A))
  → tyOf (embed {A = A} t) ≡ (r , A)
embed-type {Γ = Γ} {r = r} A t = ranked-path {Γ = Γ}
  {A = tyOf {Γ} (embed {Γ = Γ} {A = A} t)} {B = r , A}
  (cong₂ _,_ rank-equal code-equal)
  where
  u : Tm Γ
  u = embed {Γ = Γ} {A = A} t
  T : Ty Γ (I.rankOf (wellformed Γ) u)
  T = I.computed-type (wellformed Γ) u
  code-equal : term T ≡ term A
  code-equal = PT.rec (Discrete→isSet term-discrete _ _)
    (I.type-characterization (wellformed Γ) u (normal A)) (typed t)
  rank-equal : I.rankOf (wellformed Γ) u ≡ r
  rank-equal = PT.rec2 (isSetℕ _ _) (λ hT hA → sort-injective
    (type-stability (wellformed Γ) hT hA (beta-path code-equal))) (typed T) (typed A)

at : (A : Ty Γ r) → TmAt Γ A → NfAt (context Γ) (term A)
at {Γ = Γ} A (t , p) = castNF (cong (λ X → term (snd X)) p)
  (normal-at (I.body t) (I.body-normal t) (I.has-type (wellformed Γ) t))

embedAt : (A : Ty Γ r) → NfAt (context Γ) (term A) → TmAt Γ A
embedAt A t = embed {A = A} t , embed-type A t

fibre-iso : (A : Ty Γ r) → Iso (NfAt (context Γ) (term A)) (TmAt Γ A)
fibre-iso A = iso (embedAt A) (at A)
  (λ { (t , p) → Σ≡Prop (λ _ → rankedSet _ _) (I.tm-path refl) })
  (λ t → nf-path refl)

id : Sub Γ Γ
id {Γ = Γ} = S.idNF (context Γ)

comp : {Γ Δ Θ : Con} → Sub Δ Θ → Sub Γ Δ → Sub Γ Θ
comp {Γ} {Δ} {Θ} σ τ = S.composeNF
  {Γ = context Θ} {Δ = context Δ} {Θ = context Γ} (wellformed Γ) σ τ

id-left : {Γ Δ : Con} (σ : Sub Γ Δ)
  → comp {Γ} {Δ} {Δ} (id {Γ = Δ}) σ ≡ σ
id-left {Γ} {Δ} σ = S.identity-left
  {Γ = context Δ} {Δ = context Γ} (wellformed Γ) σ

id-right : {Γ Δ : Con} (σ : Sub Γ Δ)
  → comp {Γ} {Γ} {Δ} σ (id {Γ = Γ}) ≡ σ
id-right {Γ} {Δ} σ = S.identity-right
  {Γ = context Δ} {Δ = context Γ} (wellformed Γ) σ

subTy : {Γ Δ : Con} {r : Nat} → Ty Δ r → Sub Γ Δ → Ty Γ r
subTy {Γ = Γ} A σ = pullTy (wellformed Γ) σ A

subRanked : {Γ Δ : Con} → RankedTy Δ → Sub Γ Δ → RankedTy Γ
subRanked {Γ} {Δ} (r , A) σ = r , subTy {Γ} {Δ} A σ

subject : {Γ : Con} (t : Tm Γ) → NfAt (context Γ) (term (snd (tyOf {Γ} t)))
subject {Γ = Γ} t = normal-at (I.body t) (I.body-normal t) (I.has-type (wellformed Γ) t)

subTm : {Γ Δ : Con} → Tm Δ → Sub Γ Δ → Tm Γ
subTm {Γ} {Δ} t σ = I.from-normal
  (pullTm (wellformed Γ) σ (snd (tyOf {Δ} t)) (subject {Δ} t))

type-sub : {Γ Δ : Con} (t : Tm Δ) (σ : Sub Γ Δ)
  → tyOf {Γ} (subTm {Γ} {Δ} t σ) ≡ subRanked {Γ} {Δ} (tyOf {Δ} t) σ
type-sub {Γ} {Δ} t σ = embed-type {Γ = Γ} (subTy {Γ} {Δ} (snd (tyOf {Δ} t)) σ)
  (pullTm (wellformed Γ) σ (snd (tyOf {Δ} t)) (subject {Δ} t))

ty-id : {Γ : Con} {r : Nat} (A : Ty Γ r)
  → subTy {Γ} {Γ} A (id {Γ = Γ}) ≡ A
ty-id {Γ = Γ} = pullTy-identity (wellformed Γ)

ty-comp : {Γ Δ Θ : Con} {r : Nat} (A : Ty Θ r) (σ : Sub Δ Θ) (τ : Sub Γ Δ)
  → subTy {Γ} {Δ} (subTy {Δ} {Θ} A σ) τ
    ≡ subTy {Γ} {Θ} A (comp {Γ} {Δ} {Θ} σ τ)
ty-comp {Γ = Γ} {Δ = Δ} A σ τ =
  pullTy-composition (wellformed Δ) (wellformed Γ) σ τ A

subTm-sound : {Γ Δ : Con} (t : Tm Δ) (σ : Sub Γ Δ)
  → ∥ Beta (raw-act σ (I.body t)) (I.body (subTm {Γ} {Δ} t σ)) ∥₁
subTm-sound {Γ} {Δ} t σ = pullTm-sound (wellformed Γ) σ
  (snd (tyOf {Δ} t)) (subject {Δ} t)

tm-id : {Γ : Con} (t : Tm Γ) → subTm {Γ} {Γ} t (id {Γ = Γ}) ≡ t
tm-id {Γ} t = I.tm-path {Γ = context Γ}
  {t = subTm {Γ} {Γ} t (id {Γ = Γ})} {u = t}
  (normal-equal {t = I.body (subTm {Γ} {Γ} t (id {Γ = Γ}))} {u = I.body t}
  (I.body-normal (subTm {Γ} {Γ} t (id {Γ = Γ}))) (I.body-normal t)
  (PT.map (λ p → beta-trans (beta-sym p) (beta-path (replace-id (I.body t))))
    (subTm-sound {Γ} {Γ} t (id {Γ = Γ}))))

tm-comp : {Γ Δ Θ : Con} (t : Tm Θ) (σ : Sub Δ Θ) (τ : Sub Γ Δ)
  → subTm {Γ} {Δ} (subTm {Δ} {Θ} t σ) τ
    ≡ subTm {Γ} {Θ} t (comp {Γ} {Δ} {Θ} σ τ)
tm-comp {Γ} {Δ} {Θ} t σ τ = I.tm-path {Γ = context Γ}
  {t = subTm {Γ} {Δ} (subTm {Δ} {Θ} t σ) τ}
  {u = subTm {Γ} {Θ} t (comp {Γ} {Δ} {Θ} σ τ)} (normal-equal
  {t = I.body (subTm {Γ} {Δ} (subTm {Δ} {Θ} t σ) τ)}
  {u = I.body (subTm {Γ} {Θ} t (comp {Γ} {Δ} {Θ} σ τ))}
  (I.body-normal (subTm {Γ} {Δ} (subTm {Δ} {Θ} t σ) τ))
  (I.body-normal (subTm {Γ} {Θ} t (comp {Γ} {Δ} {Θ} σ τ)))
  (PT.rec3 squash₁ (λ p q e → PT.map (λ s → beta-trans (beta-sym p)
    (beta-trans (beta-replace (S.sub-images τ) (beta-sym q)) (beta-trans e s)))
    (subTm-sound {Γ} {Θ} t (comp {Γ} {Δ} {Θ} σ τ)))
    (subTm-sound {Γ} {Δ} (subTm {Δ} {Θ} t σ) τ) (subTm-sound {Δ} {Θ} t σ)
    (compose-action-sound (wellformed Γ) σ τ (I.body t))))

universe : {Γ : Con} → Nat → Ty Γ zero
universe {Γ} = P.universeNF {Γ = context Γ}

univ : {Γ : Con} → Nat → Tm Γ
univ {Γ} i = I.from-normal {Γ = context Γ} (P.universeNF {Γ = context Γ} i)

univ-type : {Γ : Con} (i : Nat)
  → tyOf {Γ} (univ {Γ} i) ≡ (zero , universe {Γ} zero)
univ-type {Γ} i = embed-type {Γ = Γ} (universe {Γ} zero)
  (P.universeNF {Γ = context Γ} i)

El : {Γ : Con} (r : Nat) (t : Tm Γ)
  → tyOf {Γ} t ≡ (zero , universe {Γ} r) → Ty Γ r
El {Γ} r t p = at {Γ = Γ} (universe {Γ} r) (t , p)

El-univ : {Γ : Con} (i : Nat)
  → El {Γ} zero (univ {Γ} i) (univ-type {Γ} i) ≡ universe {Γ} i
El-univ {Γ} i = nf-path {Γ = context Γ} {A = U zero}
  {t = El {Γ} zero (univ {Γ} i) (univ-type {Γ} i)} {u = universe {Γ} i} refl

Pi : {Γ : Con} {a b : Nat} (A : Ty Γ a)
  → Ty (ext Γ A) b → Ty Γ (max (suc a) b)
Pi {Γ} {a} {b} = P.piNF {a = a} {b = b} {Γ = context Γ}

appType : {Γ : Con} {a b : Nat} (A : Ty Γ a) (B : Ty (ext Γ A) b)
  → TmAt Γ A → Ty Γ b
appType {Γ} {a} {b} A B x = P.appType {a = a} {b = b} {Γ = context Γ}
  (wellformed Γ) A B (at {Γ = Γ} A x)

-- BEGINNORMALMODELAPP
app : {Γ : Con} {a b : Nat} (A : Ty Γ a) (B : Ty (ext Γ A) b)
  → TmAt Γ (Pi {Γ} A B) → (x : TmAt Γ A) → TmAt Γ (appType {Γ} A B x)
app {Γ} {a} {b} A B f x = embedAt {Γ = Γ} (appType {Γ} A B x)
  (P.appNF {a = a} {b = b} {Γ = context Γ} (wellformed Γ) A B
    (at {Γ = Γ} (Pi {Γ} A B) f) (at {Γ = Γ} A x))
-- ENDNORMALMODELAPP

-- Closed code-projection tests, not judgmental equality of whole records.
universe-rank-computes : fst (tyOf {ε} (univ {Γ = ε} 7)) ≡ zero
universe-rank-computes = refl

universe-type-computes : term (snd (tyOf {ε} (univ {Γ = ε} 7))) ≡ U zero
universe-type-computes = refl

decode-universe-computes : term (El {ε} zero (univ {Γ = ε} 7) (univ-type {ε} 7)) ≡ U 7
decode-universe-computes = refl
