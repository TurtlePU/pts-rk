{-# OPTIONS --cubical --safe --guardedness #-}
module PTSNaturalLaws where

-- Laws of the principal source interface. No native interpretation is used.
open import PTSPrelude
open import Cubical.Data.Sigma using (Σ≡Prop)
open import PTSNatural
import StrongCombinatory as C
import CombinatoryQuotientTypeCodes as Code
import CombinatoryQuotientAbstraction as Lambda
import CombinatoryAbstractionNaturality as LambdaAction
import CombinatoryApplication as Application
import CombinatoryTransport as Transport
open C public using
  (setCon; setTy; setTm; setSub; rankedSet;
   id-left; id-right; assoc; eta-empty;
   ty-id; ty-comp; tm-id; tm-comp; U-sub; Pi-sub)
private variable Γ Δ : Con
private variable a b r : Nat

fibre-ext : {A : Ty Γ r} {t u : TmAt Γ A} → fst t ≡ fst u → t ≡ u
fibre-ext {A = A} = Σ≡Prop (λ t → rankedSet (tyOf t) (_ , A))

p₁-pair : (A : Ty Δ r) (σ : Sub Γ Δ) (t : TmAt Γ (subTy A σ))
  → p₁ A (pair A σ t) ≡ σ
p₁-pair A σ (t , pt) = C.beta-fst σ t pt
p₂-pair : (A : Ty Δ r) (σ : Sub Γ Δ) (t : TmAt Γ (subTy A σ))
  → fst (p₂ A (pair A σ t)) ≡ fst t
p₂-pair A σ (t , pt) = C.beta-snd-derived σ t pt
pair-eta : (A : Ty Δ r) (σ : Sub Γ (ext Δ A))
  → pair A (p₁ A σ) (p₂ A σ) ≡ σ
pair-eta A σ = C.eta-pair σ

El-code : (A : Ty Γ r) → El r (codeOf A) ≡ A
El-code = Code.decoded
code-El : (r : Nat) (t : TmAt Γ (U r)) → codeOf (El r t) ≡ t
code-El r (t , pt) = fibre-ext (Code.code-decoded t pt)
El-univ : (i : Nat) → El zero (univ {Γ = Γ} i , univ-type i) ≡ U i
El-univ = C.El-univ
code-U : (i : Nat) → fst (codeOf (U {Γ = Γ} i)) ≡ univ i
code-U = Code.code-universe
code-sub : (A : Ty Δ r) (σ : Sub Γ Δ)
  → fst (codeOf (subTy A σ)) ≡ subTm (fst (codeOf A)) σ
code-sub = Code.code-substitution

subU : (r : Nat) (t : TmAt Δ (U r)) (σ : Sub Γ Δ) → TmAt Γ (U r)
subU r (t , pt) σ = subTm t σ , C.El-sub-guard r t pt σ
El-sub : (r : Nat) (t : TmAt Δ (U r)) (σ : Sub Γ Δ)
  → subTy (El r t) σ ≡ El r (subU r t σ)
El-sub r (t , pt) σ = C.El-sub-derived r t pt σ

lam-beta : (A : Ty Γ a) (B : Ty (ext Γ A) b)
  (t : TmAt (ext Γ A) B) (x : TmAt Γ A)
  → fst (app A B (lam A t) x) ≡ fst (subAt t (single A x))
lam-beta A B (t , pt) x = Lambda.direct-beta A B t pt (fst x) (argument-guard A x)
lam-sub : (A : Ty Δ a) {B : Ty (ext Δ A) b}
  (t : TmAt (ext Δ A) B) (σ : Sub Γ Δ)
  → subTm (fst (lam A t)) σ ≡ fst (lam (subTy A σ) (subAt t (lift σ A)))
lam-sub A (t , pt) σ = LambdaAction.natural A t σ

sub-function : (A : Ty Δ a) (B : Ty (ext Δ A) b)
  → TmAt Δ (Pi A B) → (σ : Sub Γ Δ)
  → TmAt Γ (Pi (subTy A σ) (subTy B (lift σ A)))
sub-function A B f σ = convert (Pi-sub A B σ) (subAt f σ)

app-sub : (A : Ty Δ a) (B : Ty (ext Δ A) b)
  (f : TmAt Δ (Pi A B)) (x : TmAt Δ A) (σ : Sub Γ Δ)
  → subTm (fst (app A B f x)) σ
    ≡ fst (app (subTy A σ) (subTy B (lift σ A)) (sub-function A B f σ) (subAt x σ))
app-sub A B f x σ =
  Application.app-natural (C.makeAp A B (snd f) (snd x)) σ
  ∙ Transport.runAp-cong (Application.mapAp (C.makeAp A B (snd f) (snd x)) σ)
      (C.makeAp (subTy A σ) (subTy B (lift σ A))
        (snd (sub-function A B f σ)) (snd (subAt x σ))) refl refl refl
