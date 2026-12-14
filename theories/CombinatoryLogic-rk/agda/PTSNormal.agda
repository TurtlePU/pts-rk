{-# OPTIONS --cubical --safe --guardedness #-}
module PTSNormal where

-- Principal binder-free normal presentation. Relevant fields are finite
-- source programs; certificates are irrelevant deductions in the independent
-- normal presentation, with separately proved ORIGINAL typing. Application
-- and substitution execute the direct hereditary algorithms.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (J)
open import Cubical.Foundations.Isomorphism using (Iso; iso)
import CombinatoryGeneratedNormal as G
import CombinatoryGeneratedEquivalence as E
import CombinatoryGeneratedSubstitutionEquivalence as SE
import CombinatoryGeneratedOperations as Operation
import CombinatoryCheckedNormal as Checked
import CombinatoryCheckedValueEquality as Equality
import CombinatoryGeneratedSubstitutions as Substitution
import CombinatoryCheckedComprehensionLaws as ComprehensionLaws
import CombinatoryCheckedCategory as Category
import CombinatoryCheckedActionLaws as Action
import CombinatoryAnnotatedCode as A
import CombinatoryNativeAnnotations as Ann
import CombinatoryCheckedTraversal as Traversal
private module Code = A.Syntax A.CatalogueAtom

-- BEGIN PTS NORMAL
Con : Set
Con = Σ Nat G.Con
length : Con → Nat
length = fst
private variable Γ Δ Θ Ξ : Con
private variable a b r : Nat

Ty : Con → Nat → Set
Ty Γ r = G.Ty (snd Γ) r
Tm : Con → Set
Tm Γ = G.Value (snd Γ)
Sub : Con → Con → Set
Sub Γ Δ = Substitution.Sub (snd Γ) (snd Δ)
RankedTy : Con → Set
RankedTy Γ = Σ Nat (Ty Γ)
tyOf : Tm Γ → RankedTy Γ
tyOf t = G.Value.rank t , G.Value.type t
TmAt : (Γ : Con) {r : Nat} → Ty Γ r → Set
TmAt Γ A = G.Tm A
Fibre : (Γ : Con) {r : Nat} → Ty Γ r → Set
Fibre Γ {r} A = Σ (Tm Γ) (λ t → tyOf t ≡ (r , A))

ε : Con
ε = zero , G.empty
ext : (Γ : Con) → Ty Γ r → Con
ext Γ A = suc (length Γ) , G.extension (snd Γ) A

embed : {Γ : Con} (A : Ty Γ r) → TmAt Γ A → Tm Γ
embed {r = r} A t = G.value r A t
embed-type : {Γ : Con} (A : Ty Γ r) (t : TmAt Γ A) → tyOf (embed A t) ≡ (r , A)
embed-type A t = refl

subTy : Ty Δ r → Sub Γ Δ → Ty Γ r
subTy A σ = Operation.reindex-type σ A
subRanked : RankedTy Δ → Sub Γ Δ → RankedTy Γ
subRanked (r , A) σ = r , subTy A σ
subAt : {A : Ty Δ r} → TmAt Δ A → (σ : Sub Γ Δ) → TmAt Γ (subTy A σ)
subAt t σ = Operation.reindex-term σ t
subTm : Tm Δ → Sub Γ Δ → Tm Γ
subTm t σ = G.value (G.Value.rank t) (subTy (G.Value.type t) σ)
  (Operation.reindex-term σ (G.Value.term t))
type-sub : (t : Tm Δ) (σ : Sub Γ Δ) → tyOf (subTm t σ) ≡ subRanked (tyOf t) σ
type-sub t σ = refl

id : Sub Γ Γ
id {Γ = Γ} = Operation.identity (snd Γ)
comp : Sub Δ Θ → Sub Γ Δ → Sub Γ Θ
comp = Operation.compose
ε-sub : Sub Γ ε
ε-sub {Γ = Γ} = Operation.terminal (snd Γ)
p : (A : Ty Γ r) → Sub (ext Γ A) Γ
p {Γ = Γ} A = Operation.projection (snd Γ) A
pair : (A : Ty Δ r) (σ : Sub Γ Δ) → TmAt Γ (subTy A σ) → Sub Γ (ext Δ A)
pair = Operation.pair
p₁ : (A : Ty Δ r) → Sub Γ (ext Δ A) → Sub Γ Δ
p₁ = Operation.first
p₂ : (A : Ty Δ r) (σ : Sub Γ (ext Δ A)) → TmAt Γ (subTy A (p₁ A σ))
p₂ = Operation.second
q : (A : Ty Γ r) → TmAt (ext Γ A) (subTy A (p A))
q A = p₂ A id

U : {Γ : Con} → Nat → Ty Γ zero
U {Γ = Γ} = G.universe (snd Γ)
codeOf : {Γ : Con} (A : Ty Γ r) → TmAt Γ (U r)
codeOf = G.as-term
El : {Γ : Con} (r : Nat) → TmAt Γ (U r) → Ty Γ r
El = G.as-type
univ : {Γ : Con} → Nat → Tm Γ
univ i = embed (U zero) (codeOf (U i))
univ-type : {Γ : Con} (i : Nat) → tyOf (univ {Γ = Γ} i) ≡ (zero , U zero)
univ-type i = refl
Pi : {Γ : Con} (A : Ty Γ a) → Ty (ext Γ A) b → Ty Γ (max (suc a) b)
Pi {Γ = Γ} = G.product (snd Γ)
lam : {Γ : Con} (A : Ty Γ a) {B : Ty (ext Γ A) b} → TmAt (ext Γ A) B → TmAt Γ (Pi A B)
lam {Γ = Γ} A = G.function (snd Γ) A
instantiate : {Γ : Con} (A : Ty Γ a) → Ty (ext Γ A) b → TmAt Γ A → Ty Γ b
instantiate {Γ = Γ} = G.instantiate (snd Γ)
app : {Γ : Con} (A : Ty Γ a) (B : Ty (ext Γ A) b)
  → TmAt Γ (Pi A B) → (x : TmAt Γ A) → TmAt Γ (instantiate A B x)
app {Γ = Γ} = G.application (snd Γ)
apply : {Γ : Con} (A : Ty Γ a) (B : Ty (ext Γ A) b) → TmAt Γ (Pi A B) → TmAt Γ A → Tm Γ
apply A B f x = embed (instantiate A B x) (app A B f x)
apply-type : {Γ : Con} (A : Ty Γ a) (B : Ty (ext Γ A) b) (f : TmAt Γ (Pi A B)) (x : TmAt Γ A)
  → tyOf (apply A B f x) ≡ (b , instantiate A B x)
apply-type A B f x = refl
-- END PTS NORMAL

-- The concrete intrinsic fibre and the fibre of computed typing agree.
-- Conversion preserves subject data even for an arbitrary equality guard.
at : {Γ : Con} (A : Ty Γ r) → Fibre Γ A → TmAt Γ A
at A (t , p) = G.convert A (cong (λ X → G.Ty.code (snd X)) p) (G.Value.term t)
embedAt : {Γ : Con} (A : Ty Γ r) → TmAt Γ A → Fibre Γ A
embedAt A t = embed A t , refl

private
  fibre-eta : {Γ : Con} (t : Tm Γ) (X : RankedTy Γ) (e : tyOf t ≡ X)
    → embedAt (snd X) (at (snd X) (t , e)) ≡ (t , e)
  fibre-eta t X e = J (λ X e → embedAt (snd X) (at (snd X) (t , e)) ≡ (t , e)) refl e

fibre-iso : {Γ : Con} (A : Ty Γ r) → Iso (TmAt Γ A) (Fibre Γ A)
fibre-iso A = iso (embedAt A) (at A) (λ { (t , p) → fibre-eta t (_ , A) p }) (λ _ → refl)

El-codeOf : {Γ : Con} (A : Ty Γ r) → El r (codeOf A) ≡ A
El-codeOf A = refl
codeOf-El : {Γ : Con} (t : TmAt Γ (U r)) → codeOf (El r t) ≡ t
codeOf-El t = refl

id-left : (σ : Sub Γ Δ) → comp id σ ≡ σ
id-left σ i = SE.from-substitution (Category.identity-left (SE.substitution σ) i)
id-right : (σ : Sub Γ Δ) → comp σ id ≡ σ
id-right σ i = SE.from-substitution (Category.identity-right (SE.substitution σ) i)
assoc : (σ : Sub Θ Ξ) (τ : Sub Δ Θ) (υ : Sub Γ Δ) → comp (comp σ τ) υ ≡ comp σ (comp τ υ)
assoc σ τ υ i = SE.from-substitution (Category.associative (SE.substitution σ) (SE.substitution τ) (SE.substitution υ) i)
terminal : (σ : Sub Γ ε) → σ ≡ ε-sub
terminal σ i = SE.from-substitution (ComprehensionLaws.terminal (SE.substitution σ) i)
first-pair : (A : Ty Δ r) (σ : Sub Γ Δ) (x : TmAt Γ (subTy A σ)) → p₁ A (pair A σ x) ≡ σ
first-pair A σ x i = SE.from-substitution (ComprehensionLaws.first-pair (E.type A) (SE.substitution σ) (E.term x) i)
second-pair : (A : Ty Δ r) (σ : Sub Γ Δ) (x : TmAt Γ (subTy A σ))
  → PathP (λ i → TmAt Γ (subTy A (first-pair A σ x i))) (p₂ A (pair A σ x)) x
second-pair A σ x i = E.from-term (ComprehensionLaws.second-pair (E.type A) (SE.substitution σ) (E.term x) i)
pair-eta : (A : Ty Δ r) (σ : Sub Γ (ext Δ A)) → pair A (p₁ A σ) (p₂ A σ) ≡ σ
pair-eta A σ i = SE.from-substitution (ComprehensionLaws.pair-eta (E.type A) (SE.substitution σ) i)

ty-id : (A : Ty Γ r) → subTy A id ≡ A
ty-id {Γ = Γ} A i = E.from-type (Action.type-identity (E.context (snd Γ)) (E.type A) i)
ty-comp : (A : Ty Θ r) (σ : Sub Δ Θ) (τ : Sub Γ Δ) → subTy (subTy A σ) τ ≡ subTy A (comp σ τ)
ty-comp A σ τ i = E.from-type (Action.type-compose (SE.substitution σ) (SE.substitution τ) (E.type A) i)
tm-id : (t : Tm Γ) → subTm t id ≡ t
tm-id {Γ = Γ} t i = G.value (G.Value.rank t)
  (ty-id (G.Value.type t) i)
  (E.from-term (Action.term-identity (E.context (snd Γ)) (E.term (G.Value.term t)) i))
tm-comp : (t : Tm Θ) (σ : Sub Δ Θ) (τ : Sub Γ Δ) → subTm (subTm t σ) τ ≡ subTm t (comp σ τ)
tm-comp {Γ = Γ} t σ τ = cong E.from-value
  (Equality.subject-injective (E.context (snd Γ))
    (E.value (subTm (subTm t σ) τ)) (E.value (subTm t (comp σ τ)))
    (λ i → Checked.Tm.code (Action.term-compose (SE.substitution σ) (SE.substitution τ)
      {A = E.type (G.Value.type t)} (E.term (G.Value.term t)) i)))

normalize : (Γ : Con) (t : Code.Code (length Γ)) → Ann.Coherent (Checked.native (E.context (snd Γ))) t → Tm Γ
normalize Γ t c = E.from-value (Traversal.normalize (E.context (snd Γ)) t c)
normalization-history : (Γ : Con) (t : Code.Code (length Γ)) (p q : Ann.Coherent (Checked.native (E.context (snd Γ))) t)
  → normalize Γ t p ≡ normalize Γ t q
normalization-history Γ t p q = refl
