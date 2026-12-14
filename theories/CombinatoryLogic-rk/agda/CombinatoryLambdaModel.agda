{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryLambdaModel where

-- A lambda/Pi presentation DERIVED in the intrinsic binder-free source.
-- These are operations on its actual quotient, not additional constructors.
-- Original-syntax interpretation can therefore target ordinary typed fibres.
open import PTSPrelude
open import Cubical.Data.Sigma using (Σ≡Prop)
import StrongCombinatory as C
import CombinatoryQuotientTypeCodes as Codes
import CombinatoryQuotientAbstraction as Lambda
import CombinatoryAbstractionNaturality as LambdaAction
import CombinatoryApplication as Application
import CombinatoryLogical as Logical

open C public using (Con; Ty; Tm; Sub; RankedTy; TmAt; empty; ext; tyOf;
  id; comp; eps; subTy; subTm; subRanked; wk; q; U; univ; Pi)
private variable Γ Δ : Con
private variable a b r : Nat

codeOf : (A : Ty Γ r) → TmAt Γ (U r)
codeOf A = Codes.code A , Codes.sorted A

decode : TmAt Γ (U r) → Ty Γ r
decode {r = r} (t , p) = C.El r t p

decode-code : (A : Ty Γ r) → decode (codeOf A) ≡ A
decode-code = Codes.decoded

code-decode : (t : TmAt Γ (U r)) → codeOf (decode t) ≡ t
code-decode {r = r} (t , p) = Σ≡Prop (λ u → C.rankedSet (tyOf u) (zero , U r)) (Codes.code-decoded t p)

reindex : {A : Ty Δ r} → TmAt Δ A → (σ : Sub Γ Δ) → TmAt Γ (subTy A σ)
reindex (t , p) σ = subTm t σ , cong (λ X → subRanked X σ) p

lam : (A : Ty Γ a) {B : Ty (ext Γ A) b} → TmAt (ext Γ A) B → TmAt Γ (Pi A B)
lam A {B} (t , p) = Lambda.abstraction A t , Lambda.classifier A B t p

single : (A : Ty Γ a) → TmAt Γ A → Sub Γ (ext Γ A)
single A (x , px) = C.single A x (Logical.argument-guard A x px)

instantiate : (A : Ty Γ a) → Ty (ext Γ A) b → TmAt Γ A → Ty Γ b
instantiate A B x = subTy B (single A x)

certificate : (A : Ty Γ a) (B : Ty (ext Γ A) b) (f : TmAt Γ (Pi A B)) (x : TmAt Γ A)
  → C.Ap (fst f) (fst x)
certificate {a = a} {b = b} A B (f , pf) (x , px) = C.ap a b A B pf (Logical.argument-guard A x px)

app : (A : Ty Γ a) (B : Ty (ext Γ A) b) → TmAt Γ (Pi A B)
  → (x : TmAt Γ A) → TmAt Γ (instantiate A B x)
app A B f x = C.runAp (certificate A B f x) , refl

-- Full equality in the ordinary typed fibre, with the retained original
-- lambda annotation and exact dependent result after substitution.
beta : (A : Ty Γ a) (B : Ty (ext Γ A) b) (t : TmAt (ext Γ A) B) (x : TmAt Γ A)
  → app A B (lam A t) x ≡ reindex t (single A x)
beta {b = b} A B (t , pt) (x , px) = Σ≡Prop
  (λ u → C.rankedSet (tyOf u) (b , instantiate A B (x , px)))
  (Lambda.direct-beta A B t pt x (Logical.argument-guard A x px))

convert : {A B : Ty Γ r} → A ≡ B → TmAt Γ A → TmAt Γ B
convert {r = r} p (t , pt) = t , pt ∙ λ i → r , p i

convert-subject : {A B : Ty Γ r} (p : A ≡ B) (t : TmAt Γ A) → fst (convert p t) ≡ fst t
convert-subject p t = refl

code-action : (A : Ty Δ r) (σ : Sub Γ Δ)
  → fst (codeOf (subTy A σ)) ≡ subTm (fst (codeOf A)) σ
code-action = Codes.code-substitution

lam-action : (A : Ty Δ a) {B : Ty (ext Δ A) b} (t : TmAt (ext Δ A) B) (σ : Sub Γ Δ)
  → subTm (fst (lam A t)) σ
    ≡ fst (lam (subTy A σ) (reindex t (C.lift σ A)))
lam-action A (t , pt) σ = LambdaAction.natural A t σ

app-action : (A : Ty Δ a) (B : Ty (ext Δ A) b) (f : TmAt Δ (Pi A B)) (x : TmAt Δ A)
  (σ : Sub Γ Δ) → subTm (fst (app A B f x)) σ ≡ C.runAp (Application.mapAp (certificate A B f x) σ)
app-action A B f x σ = Application.app-natural (certificate A B f x) σ
