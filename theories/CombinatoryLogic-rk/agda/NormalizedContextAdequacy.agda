{-# OPTIONS --cubical --safe --guardedness #-}
module NormalizedContextAdequacy where

-- Exact native-context adequacy of the inductive-recursive normal contexts.
-- Ranks and typing witnesses do not create additional context inhabitants.
open import PTSPrelude
open import BoundedReduction
open import NativeTyping
open import NativeRanks using (sort-rank-unique)
open import NativeAlgebra using (fin-cases)
open import NativeSubstitution using (typed-identity; weakening)
open import NativePreservation using (context-last-change)
open import NativeConfluence using (steps-beta)
open import NativeRankCoverage using (normalize-typed)
open import NativeNormalization using (nf; nf-normal; nf-typed; nf-reduces)
open import NativeCertificates using (term-discrete)
open import NormalizedFamilies
open import NormalizedContexts using (Con; ε; ext; length; context; wellformed)
open import Cubical.Foundations.Prelude using (J; isProp)
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Foundations.Isomorphism using (Iso; iso)
open import Cubical.Data.Sigma using (_×_; discreteΣ; Σ≡Prop)
open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Nat.Properties using (discreteℕ; znots)
open import Cubical.Relation.Nullary using (Discrete; Dec; yes; no; Discrete→isSet)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation as PT

private
  variable n r s : Nat

  ContextView : Nat → Set
  ContextView zero = Unit
  ContextView (suc n) = Context n × Term n

  split-context : {n : Nat} → Context n → ContextView n
  split-context empty = tt
  split-context (extend Γ A) = Γ , A

  unsplit : {n : Nat} → ContextView n → Context n
  unsplit {zero} _ = empty
  unsplit {suc n} (Γ , A) = extend Γ A

  split-recovers : {n : Nat} (Γ : Context n) → unsplit (split-context Γ) ≡ Γ
  split-recovers empty = refl
  split-recovers (extend Γ A) = refl

native-context-discrete : {n : Nat} → Discrete (Context n)
native-context-discrete {zero} Γ Δ = yes (sym (split-recovers Γ) ∙ split-recovers Δ)
native-context-discrete {suc n} Γ Δ with
  discreteΣ (native-context-discrete {n}) (λ _ → term-discrete)
    (split-context Γ) (split-context Δ)
... | yes p = yes (sym (split-recovers Γ) ∙
  cong (λ x → extend (fst x) (snd x)) p ∙ split-recovers Δ)
... | no bad = no (λ p → bad (cong split-context p))

NativeContext : Set
NativeContext = Σ Nat Context

native-discrete : Discrete NativeContext
native-discrete = discreteΣ discreteℕ (λ _ → native-context-discrete)

native-isSet : isSet NativeContext
native-isSet = Discrete→isSet native-discrete

decode : Con → NativeContext
decode Γ = length Γ , context Γ

private
  parent-of : {n : Nat} → Context n → NativeContext
  parent-of empty = zero , empty
  parent-of (extend {n} Γ A) = n , Γ

  parent : NativeContext → NativeContext
  parent γ = parent-of (snd γ)

  declaration-of : {n : Nat} → Context n → Σ Nat Term
  declaration-of empty = zero , U zero
  declaration-of (extend {n} Γ A) = n , A

  declaration : NativeContext → Σ Nat Term
  declaration γ = declaration-of (snd γ)

  scoped-term : {n : Nat} → Term n → Σ Nat Term
  scoped-term {n} t = n , t

  same-scoped-term : {n : Nat} {t u : Term n}
    → scoped-term t ≡ scoped-term u → t ≡ u
  same-scoped-term {n} {t} {u} p =
    subst (λ q → PathP (λ i → Term (q i)) t u)
      (isSetℕ n n (cong fst p) refl) (cong snd p)

  same-rank : {Γ : Con} {r s : Nat}
    (A : TyNF (context Γ) r) (B : TyNF (context Γ) s)
    → term A ≡ term B → r ≡ s
  same-rank {Γ} A B p = PT.rec2 (isSetℕ _ _)
    (λ h k → sort-rank-unique
      (subst (λ t → Typ (context Γ) t _) p h) k) (typed A) (typed B)

  same-extension : (Γ : Con) {r s : Nat}
    (A : TyNF (context Γ) r) (B : TyNF (context Γ) s)
    → term A ≡ term B → ext Γ A ≡ ext Γ B
  same-extension Γ {r} A B p =
    J (λ s q → (B : TyNF (context Γ) s)
      → term A ≡ term B → ext Γ A ≡ ext Γ B)
      (λ B p → cong (ext Γ) (nf-path p)) (same-rank A B p) B p

  extension-path : {Γ Δ : Con} → Γ ≡ Δ
    → {r s : Nat} (A : TyNF (context Γ) r) (B : TyNF (context Δ) s)
    → scoped-term (term A) ≡ scoped-term (term B)
    → ext Γ A ≡ ext Δ B
  extension-path {Γ} p = J
    (λ Δ p → {r s : Nat} (A : TyNF (context Γ) r) (B : TyNF (context Δ) s)
      → scoped-term (term A) ≡ scoped-term (term B) → ext Γ A ≡ ext Δ B)
    (λ A B q → same-extension Γ A B (same-scoped-term q)) p

-- BEGINCONTEXTADEQUACY
decode-injective : (Γ Δ : Con) → decode Γ ≡ decode Δ → Γ ≡ Δ
decode-injective ε ε p = refl
decode-injective ε (ext Δ B) p = Empty.rec (znots (cong fst p))
decode-injective (ext Γ A) ε p = Empty.rec (znots (sym (cong fst p)))
decode-injective (ext Γ A) (ext Δ B) p = extension-path
  (decode-injective Γ Δ (cong parent p)) A B (cong declaration p)

con-discrete : Discrete Con
con-discrete Γ Δ with native-discrete (decode Γ) (decode Δ)
... | yes p = yes (decode-injective Γ Δ p)
... | no bad = no (λ p → bad (cong decode p))

con-isSet : isSet Con
con-isSet = Discrete→isSet con-discrete
-- ENDCONTEXTADEQUACY

NormalContext : Context n → Set
NormalContext empty = Unit
NormalContext (extend Γ A) = NormalContext Γ × Normal A

normal-context-isProp : (Γ : Context n) → isProp (NormalContext Γ)
normal-context-isProp empty = isPropUnit
normal-context-isProp (extend Γ A) = isProp× (normal-context-isProp Γ) normal-isProp

decoded-normal : (Γ : Con) → NormalContext (context Γ)
decoded-normal ε = tt
decoded-normal (ext Γ A) = decoded-normal Γ , normal A

Representation : {n : Nat} → Context n → Set
Representation {n} Γ = Σ Con (λ Δ → decode Δ ≡ (n , Γ))

representation-isProp : (Γ : Context n) → isProp (Representation Γ)
representation-isProp Γ (Δ , p) (Θ , q) =
  Σ≡Prop (λ Θ → native-isSet (decode Θ) _)
    (decode-injective Δ Θ (p ∙ sym q))

private
  extend-representation : (Δ : Con) {n : Nat} {Γ : Context n}
    → decode Δ ≡ (n , Γ) → {r : Nat} (A : Term n)
    → Normal A → Typ Γ A (U r) → Representation (extend Γ A)
  extend-representation Δ p = J
    (λ γ p → {r : Nat} (A : Term (fst γ)) → Normal A
      → Typ (snd γ) A (U r) → Representation (extend (snd γ) A))
    (λ A nA hA → ext Δ (normal-at A nA ∣ hA ∣₁) , refl) p

  WFView : Context n → Set
  WFView empty = Unit
  WFView (extend Γ A) = WellFormed Γ × Σ Nat (λ r → Typ Γ A (U r))

  wf-view : {Γ : Context n} → WellFormed Γ → WFView Γ
  wf-view wf-empty = tt
  wf-view (wf-extend {r = r} wf h) = wf , r , h

represent : (Γ : Context n) → NormalContext Γ → WellFormed Γ → Representation Γ
represent empty normal wf = ε , refl
represent (extend Γ A) (nΓ , nA) wf with wf-view wf
... | wfΓ , r , hA with represent Γ nΓ wfΓ
... | Δ , p = extend-representation Δ p A nA hA

represent-mere : (Γ : Context n) → NormalContext Γ
  → ∥ WellFormed Γ ∥₁ → Representation Γ
represent-mere Γ nΓ = PT.rec (representation-isProp Γ) (represent Γ nΓ)

represent-retraction : (Γ : Con)
  → fst (represent-mere (context Γ) (decoded-normal Γ) (wellformed Γ)) ≡ Γ
represent-retraction Γ = decode-injective _ Γ
  (snd (represent-mere (context Γ) (decoded-normal Γ) (wellformed Γ)))

NormalNative : Set
NormalNative = Σ NativeContext (λ γ → NormalContext (snd γ) × ∥ WellFormed (snd γ) ∥₁)

to-native : Con → NormalNative
to-native Γ = decode Γ , decoded-normal Γ , wellformed Γ

from-native : NormalNative → Con
from-native ((n , Γ) , nΓ , wf) = fst (represent-mere Γ nΓ wf)

from-to-native : (Γ : Con) → from-native (to-native Γ) ≡ Γ
from-to-native = represent-retraction

to-from-native : (γ : NormalNative) → to-native (from-native γ) ≡ γ
to-from-native ((n , Γ) , nΓ , wf) =
  Σ≡Prop (λ δ → isProp× (normal-context-isProp (snd δ)) squash₁)
    (snd (represent-mere Γ nΓ wf))

-- Exact correspondence, not a quotient by context conversion.
normal-context-iso : Iso Con NormalNative
normal-context-iso = iso to-native from-native to-from-native from-to-native

-- Normalizing a telescope changes its declarations, not its variables or
-- subjects. Both context-change maps are derived from the ORIGINAL rules.
ContextMap : Context n → Context n → Set
ContextMap Γ Δ = ∀ i → Typ Δ (var i) (lookup Γ i)

private
  lift-context-map : {Γ Δ : Context n}
    → ContextMap Γ Δ → (A : Term n) → ContextMap (extend Γ A) (extend Δ A)
  lift-context-map {Γ = Γ} {Δ} h A i = fin-cases
    (λ i → Typ (extend Δ A) (var i) (lookup (extend Γ A) i)) i
    (lookup-var fzero) (λ j → weakening (h j))

record ContextNormalization (Γ : Context n) : Set where
  constructor normalized-context
  field
    target : Context n
    target-normal : NormalContext target
    target-wellformed : WellFormed target
    forward-images : ContextMap Γ target
    backward-images : ContextMap target Γ
open ContextNormalization public

normalize-context : (Γ : Context n) → WellFormed Γ → ContextNormalization Γ
normalize-context empty wf = normalized-context empty tt wf-empty
  (λ i → lookup-var i) (λ i → lookup-var i)
normalize-context (extend Γ A) wf with wf-view wf
... | wfΓ , r , hA with normalize-context Γ wfΓ
... | normalized-context Δ nΔ wfΔ forward backward =
  normalized-context (extend Δ (nf result)) (nΔ , nf-normal result)
    (wf-extend wfΔ (nf-typed result))
    (λ i → context-last-change hAΔ betaA
      (lift-context-map {Γ = Γ} {Δ = Δ} forward A i))
    (λ i → typed-identity (lift-context-map {Γ = Δ} {Δ = Γ} backward A)
      (context-last-change (nf-typed result) (beta-sym betaA) (lookup-var i)))
  where
  hAΔ : Typ Δ A (U r)
  hAΔ = typed-identity forward hA

  result = normalize-typed wfΔ hAΔ

  betaA : Beta A (nf result)
  betaA = steps-beta (nf-reduces result)

context-forward : {Γ : Context n} (c : ContextNormalization Γ) {t A : Term n}
  → Typ Γ t A → Typ (target c) t A
context-forward c = typed-identity (forward-images c)

context-backward : {Γ : Context n} (c : ContextNormalization Γ) {t A : Term n}
  → Typ (target c) t A → Typ Γ t A
context-backward c = typed-identity (backward-images c)

context-normal-forward : {Γ : Context n} (c : ContextNormalization Γ) {A : Term n}
  → NfAt Γ A → NfAt (target c) A
context-normal-forward c (normal-at t nt ht) = normal-at t nt
  (PT.map (context-forward c) ht)

context-normal-backward : {Γ : Context n} (c : ContextNormalization Γ) {A : Term n}
  → NfAt (target c) A → NfAt Γ A
context-normal-backward c (normal-at t nt ht) = normal-at t nt
  (PT.map (context-backward c) ht)

-- The normal term and its exact native type are unchanged in this isomorphism.
context-normal-iso : {Γ : Context n} (c : ContextNormalization Γ) (A : Term n)
  → Iso (NfAt Γ A) (NfAt (target c) A)
context-normal-iso c A = iso (context-normal-forward c) (context-normal-backward c)
  (λ t → nf-path refl) (λ t → nf-path refl)

normalized-context-representation : {Γ : Context n} (c : ContextNormalization Γ)
  → Representation (target c)
normalized-context-representation c = represent (target c)
  (target-normal c) (target-wellformed c)

private
  reduced-universe : Term zero
  reduced-universe = app (lam (U zero) (var fzero)) (U zero)

  reduced-sorted : Typ empty reduced-universe (U zero)
  reduced-sorted = application (abstraction (universe zero) (lookup-var fzero))
    (universe zero)

  dependent-context : Context 2
  dependent-context = extend (extend empty reduced-universe) (var fzero)

  dependent-wellformed : WellFormed dependent-context
  dependent-wellformed = wf-extend (wf-extend wf-empty reduced-sorted)
    (conversion (lookup-var fzero) (universe zero) (beta-step beta))

normalizes-dependent-context : target (normalize-context dependent-context dependent-wellformed)
  ≡ extend (extend empty (U zero)) (var fzero)
normalizes-dependent-context = refl

retains-dependent-typing : Typ
  (target (normalize-context dependent-context dependent-wellformed))
  (var fzero) (lookup dependent-context fzero)
retains-dependent-typing = context-forward
  (normalize-context dependent-context dependent-wellformed) (lookup-var fzero)

reflects-dependent-typing : Typ dependent-context (var fzero) (var (fsuc fzero))
reflects-dependent-typing = context-backward
  (normalize-context dependent-context dependent-wellformed) (lookup-var fzero)
