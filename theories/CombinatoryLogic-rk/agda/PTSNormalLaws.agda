{-# OPTIONS --cubical --safe --guardedness #-}
module PTSNormalLaws where

open import PTSPrelude
open import PTSNormal
import CombinatoryGeneratedOperations as Op
import CombinatoryGeneratedEquivalence as E
import CombinatoryGeneratedSubstitutionEquivalence as SE
import CombinatoryCheckedModelLaws as Laws
private variable Γ Δ : Con
private variable a b r : Nat

single : {Γ : Con} (A : Ty Γ a) → TmAt Γ A → Sub Γ (ext Γ A)
single {Γ = Γ} = Op.single (snd Γ)
lift : {Γ Δ : Con} (A : Ty Δ a) (σ : Sub Γ Δ) → Sub (ext Γ (subTy A σ)) (ext Δ A)
lift A σ = Op.lift σ A

U-sub : (σ : Sub Γ Δ) (i : Nat) → subTy (U {Γ = Δ} i) σ ≡ U {Γ = Γ} i
U-sub σ r i = E.from-type (Laws.universe-sub (SE.substitution σ) r i)
codeOf-sub : (σ : Sub Γ Δ) (A : Ty Δ r)
  → PathP (λ i → TmAt Γ (U-sub σ r i))
    (subAt (codeOf A) σ) (codeOf (subTy A σ))
codeOf-sub σ A i = E.from-term (Laws.code-sub (SE.substitution σ) (E.type A) i)

sub-code : (σ : Sub Γ Δ) (r : Nat) → TmAt Δ (U r) → TmAt Γ (U r)
sub-code σ r t = E.from-term (Laws.decoded-input (SE.substitution σ) r (E.term t))
El-sub : (σ : Sub Γ Δ) (r : Nat) (t : TmAt Δ (U r))
  → subTy (El r t) σ ≡ El r (sub-code σ r t)
El-sub σ r t i = E.from-type (Laws.decode-sub (SE.substitution σ) r (E.term t) i)
Pi-sub : (σ : Sub Γ Δ) (A : Ty Δ a) (B : Ty (ext Δ A) b)
  → subTy (Pi A B) σ ≡ Pi (subTy A σ) (subTy B (lift A σ))
Pi-sub σ A B i = E.from-type (Laws.product-sub (SE.substitution σ) (E.type A) (E.type B) i)
lam-sub : (σ : Sub Γ Δ) (A : Ty Δ a) {B : Ty (ext Δ A) b} (t : TmAt (ext Δ A) B)
  → PathP (λ i → TmAt Γ (Pi-sub σ A B i))
    (subAt (lam A t) σ)
    (lam (subTy A σ) (subAt t (lift A σ)))
lam-sub σ A t i = E.from-term (Laws.function-sub (SE.substitution σ) (E.type A) (E.term t) i)

instantiate-single : {Γ : Con} (A : Ty Γ a) (B : Ty (ext Γ A) b) (x : TmAt Γ A)
  → instantiate A B x ≡ subTy B (single A x)
instantiate-single {Γ = Γ} A B x i = E.from-type (Laws.instantiate-single (E.context (snd Γ)) (E.type A) (E.type B) (E.term x) i)
beta : {Γ : Con} (A : Ty Γ a) {B : Ty (ext Γ A) b} (t : TmAt (ext Γ A) B) (x : TmAt Γ A)
  → PathP (λ i → TmAt Γ (instantiate-single A B x i))
    (app A B (lam A t) x) (subAt t (single A x))
beta {Γ = Γ} A t x i = E.from-term (Laws.beta (E.context (snd Γ)) (E.type A) (E.term t) (E.term x) i)

module ApplicationSub {Γ Δ : Con} {a b : Nat} (σ : Sub Γ Δ) (A : Ty Δ a) (B : Ty (ext Δ A) b)
  (f : TmAt Δ (Pi A B)) (x : TmAt Δ A) where

  private module L = Laws.ApplicationSub (SE.substitution σ) (E.type A) (E.type B) (E.term f) (E.term x)
  domain : Ty Γ a
  domain = E.from-type L.domain
  body : Ty (ext Γ domain) b
  body = E.from-type L.body
  function : TmAt Γ (Pi domain body)
  function = E.from-term L.function
  argument : TmAt Γ domain
  argument = E.from-term L.argument
  result-type : subTy (instantiate A B x) σ ≡ instantiate domain body argument
  result-type i = E.from-type (L.result-type i)
  naturality : PathP (λ i → TmAt Γ (result-type i))
    (subAt (app A B f x) σ) (app domain body function argument)
  naturality i = E.from-term (L.naturality i)
