{-# OPTIONS --cubical --safe --guardedness #-}
module PTSNatural where

-- Principal natural-model interface over the actual Strong QIIRT carriers.
-- Abstraction is the total binder-free compiler, not a new term constructor.
-- Original-PTS adequacy and the concrete Church realization are separate.
open import PTSPrelude
import StrongCombinatory as C
import CombinatoryQuotientTypeCodes as Code
import CombinatoryQuotientAbstraction as Lambda

open C public using
  (Con; Ty; Tm; Sub; RankedTy; tyOf; TmAt; ext;
   subTy; subTm; subRanked; id; comp; U; univ; Pi)
  renaming (empty to ε; eps to ε-sub)
private variable Γ Δ Θ : Con
private variable a b r : Nat

embed : (A : Ty Γ r) → TmAt Γ A → Tm Γ
embed A = fst
embed-type : (A : Ty Γ r) (t : TmAt Γ A) → tyOf (embed A t) ≡ (r , A)
embed-type A = snd

subAt : {A : Ty Δ r} → TmAt Δ A → (σ : Sub Γ Δ) → TmAt Γ (subTy A σ)
subAt (t , p) σ = subTm t σ , cong (λ X → subRanked X σ) p
type-sub : (t : Tm Δ) (σ : Sub Γ Δ) → tyOf (subTm t σ) ≡ subRanked (tyOf t) σ
type-sub t σ = refl

p : (A : Ty Γ r) → Sub (ext Γ A) Γ
p = C.wk
pair : (A : Ty Δ r) (σ : Sub Γ Δ) → TmAt Γ (subTy A σ) → Sub Γ (ext Δ A)
pair A σ (t , pt) = C.pair σ t pt
p₁ : (A : Ty Δ r) → Sub Γ (ext Δ A) → Sub Γ Δ
p₁ A = C.fstS
p₂ : (A : Ty Δ r) (σ : Sub Γ (ext Δ A)) → TmAt Γ (subTy A (p₁ A σ))
p₂ A σ = C.sndS σ , C.sndType σ
q : (A : Ty Γ r) → TmAt (ext Γ A) (subTy A (p A))
q A = p₂ A id

codeOf : (A : Ty Γ r) → TmAt Γ (U r)
codeOf A = Code.code A , Code.sorted A
El : (r : Nat) → TmAt Γ (U r) → Ty Γ r
El r (t , pt) = C.El r t pt
univ-type : (i : Nat) → tyOf (univ {Γ = Γ} i) ≡ (zero , U zero)
univ-type = C.univType

convert : {A B : Ty Γ r} → A ≡ B → TmAt Γ A → TmAt Γ B
convert {r = r} e (t , pt) = t , pt ∙ (λ i → r , e i)

lam : (A : Ty Γ a) {B : Ty (ext Γ A) b} → TmAt (ext Γ A) B → TmAt Γ (Pi A B)
lam A {B} (t , pt) = Lambda.abstraction A t , Lambda.classifier A B t pt

argument-guard : (A : Ty Γ a) (x : TmAt Γ A)
  → tyOf (fst x) ≡ (a , subTy A id)
argument-guard {a = a} A x = snd x ∙ (λ i → a , sym (C.ty-id A) i)
single : (A : Ty Γ a) → TmAt Γ A → Sub Γ (ext Γ A)
single A x = C.single A (fst x) (argument-guard A x)
lift : (σ : Sub Γ Δ) (A : Ty Δ a) → Sub (ext Γ (subTy A σ)) (ext Δ A)
lift = C.lift

app : (A : Ty Γ a) (B : Ty (ext Γ A) b)
  → TmAt Γ (Pi A B) → (x : TmAt Γ A) → TmAt Γ (subTy B (single A x))
app A B (f , pf) x = C.app A B f (fst x) pf (snd x) , refl
