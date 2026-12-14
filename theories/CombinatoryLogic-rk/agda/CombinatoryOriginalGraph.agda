{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryOriginalGraph where

-- Context-relative meaning of the ORIGINAL annotated syntax in the strong
-- source quotient. Application stores an ordinary actual source certificate;
-- no native typing or wanted quotation theorem is a constructor premise.
-- This graph is a bridge, not an assertion that every native term is typed.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import BoundedReduction as Raw
import StrongCombinatory as C
import CombinatoryQuotientTypeCodes as Codes
import CombinatoryQuotientAbstraction as Lambda
import CombinatoryAbstractionNaturality as LambdaAction
import CombinatoryApplication as Application
import CombinatoryLiteralImageNaturality as ImageAction
import CombinatoryRepNaturality as Rep
import CatalogueStages as St

Environment : Nat → C.Con → Set
Environment n Γ = Fin n → C.Tm Γ

-- The recursive body is interpreted over the actual source comprehension.
data Graph {n : Nat} {Γ : C.Con} (ν : Environment n Γ) : Raw.Raw Nat n → C.Tm Γ → Set where
  universe : (i : Nat) → Graph ν (Raw.U i) (C.univ i)
  variable-term : (i : Fin n) → Graph ν (Raw.var i) (ν i)
  product : ∀ {a b A B} (D : C.Ty Γ a) (E : C.Ty (C.ext Γ D) b)
    → Graph ν A (Codes.code D) → Graph (C.extendEnv ν D) B (Codes.code E)
    → Graph ν (Raw.pi A B) (Codes.code (C.Pi D E))
  abstraction : ∀ {a A b} (D : C.Ty Γ a) (t : C.Tm (C.ext Γ D))
    → Graph ν A (Codes.code D) → Graph (C.extendEnv ν D) b t
    → Graph ν (Raw.lam A b) (Lambda.abstraction D t)
  application : ∀ {f x u v} (d : C.Ap u v)
    → Graph ν f u → Graph ν x v → Graph ν (Raw.app f x) (C.runAp d)

at-value : ∀ {n Γ} {ν : Environment n Γ} {t u v} → u ≡ v → Graph ν t u → Graph ν t v
at-value {ν = ν} {t} p = subst (Graph ν t) p

at-environment : ∀ {n Γ} {ν μ : Environment n Γ} {t v} → ν ≡ μ → Graph ν t v → Graph μ t v
at-environment {t = t} {v} p = subst (λ ν → Graph ν t v) p

natural : ∀ {n Γ Δ} {ν : Environment n Γ} {t v}
  → Graph ν t v → (σ : C.Sub Δ Γ) → Graph (Rep.reindex-env ν σ) t (C.subTm v σ)
natural (universe i) σ = at-value (sym (C.univ-sub i σ)) (universe i)
natural (variable-term i) σ = variable-term i
natural {ν = ν} (product D E d e) σ = at-value
  (cong Codes.code (sym (C.Pi-sub D E σ)) ∙ Codes.code-substitution (C.Pi D E) σ)
  (product (C.subTy D σ) (C.subTy E (C.lift σ D))
    (at-value (sym (Codes.code-substitution D σ)) (natural d σ))
    (at-environment (ImageAction.environment ν D σ)
      (at-value (sym (Codes.code-substitution E (C.lift σ D))) (natural e (C.lift σ D)))))
natural {ν = ν} (abstraction D t d e) σ = at-value
  (sym (LambdaAction.natural D t σ))
  (abstraction (C.subTy D σ) (C.subTm t (C.lift σ D))
    (at-value (sym (Codes.code-substitution D σ)) (natural d σ))
    (at-environment (ImageAction.environment ν D σ) (natural e (C.lift σ D))))
natural (application d f x) σ = at-value (sym (Application.app-natural d σ))
  (application (Application.mapAp d σ) (natural f σ) (natural x σ))

renamed-environment : ∀ {m n Γ a} (ρ : Fin m → Fin n) (ν : Environment m Γ) (μ : Environment n Γ)
  (D : C.Ty Γ a) → ((i : Fin m) → ν i ≡ μ (ρ i))
  → (i : Fin (suc m)) → C.extendEnv ν D i ≡ C.extendEnv μ D (Raw.liftRenaming ρ i)
renamed-environment ρ ν μ D p i = St.fin-cases
  (λ i → C.extendEnv ν D i ≡ C.extendEnv μ D (Raw.liftRenaming ρ i)) i refl
  (λ j → cong (λ t → C.subTm t (C.wk D)) (p j))

rename : ∀ {m n Γ} {ν : Environment m Γ} (ρ : Fin m → Fin n) (μ : Environment n Γ)
  → ((i : Fin m) → ν i ≡ μ (ρ i))
  → ∀ {t v} → Graph ν t v → Graph μ (Raw.rename ρ t) v
rename ρ μ p (universe i) = universe i
rename ρ μ p (variable-term i) = at-value (sym (p i)) (variable-term (ρ i))
rename {ν = ν} ρ μ p (product D E d e) = product D E (rename ρ μ p d)
  (rename (Raw.liftRenaming ρ) (C.extendEnv μ D) (renamed-environment ρ ν μ D p) e)
rename {ν = ν} ρ μ p (abstraction D t d e) = abstraction D t (rename ρ μ p d)
  (rename (Raw.liftRenaming ρ) (C.extendEnv μ D) (renamed-environment ρ ν μ D p) e)
rename ρ μ p (application d f x) = application d (rename ρ μ p f) (rename ρ μ p x)

-- Simultaneous ORIGINAL raw substitution is interpreted without evaluating
-- native terms or choosing a representative of any source quotient value.
lifted-arguments : ∀ {m n Γ a} {ν : Environment m Γ} (μ : Environment n Γ)
  (σ : Fin m → Raw.Raw Nat n) (D : C.Ty Γ a)
  → ((i : Fin m) → Graph μ (σ i) (ν i))
  → (i : Fin (suc m)) → Graph (C.extendEnv μ D) (Raw.liftSubstitution σ i) (C.extendEnv ν D i)
lifted-arguments {ν = ν} μ σ D arguments i = St.fin-cases
  (λ i → Graph (C.extendEnv μ D) (Raw.liftSubstitution σ i) (C.extendEnv ν D i)) i
  (variable-term fzero)
  (λ j → rename fsuc (C.extendEnv μ D) (λ k → refl) (natural (arguments j) (C.wk D)))

replace : ∀ {m n Γ} {ν : Environment m Γ} (μ : Environment n Γ)
  (σ : Fin m → Raw.Raw Nat n) → ((i : Fin m) → Graph μ (σ i) (ν i))
  → ∀ {t v} → Graph ν t v → Graph μ (Raw.replace σ t) v
replace μ σ arguments (universe i) = universe i
replace μ σ arguments (variable-term i) = arguments i
replace {ν = ν} μ σ arguments (product D E d e) = product D E (replace μ σ arguments d)
  (replace (C.extendEnv μ D) (Raw.liftSubstitution σ) (lifted-arguments μ σ D arguments) e)
replace {ν = ν} μ σ arguments (abstraction D t d e) = abstraction D t (replace μ σ arguments d)
  (replace (C.extendEnv μ D) (Raw.liftSubstitution σ) (lifted-arguments μ σ D arguments) e)
replace μ σ arguments (application d f x) = application d (replace μ σ arguments f) (replace μ σ arguments x)

import SCoherence as Coherence
import CombinatoryLogical as Logical

single-arguments : ∀ {n Γ a} (ν : Environment n Γ) (D : C.Ty Γ a)
  {x : Raw.Raw Nat n} {v : C.Tm Γ} (gx : Graph ν x v) (px : C.tyOf v ≡ (a , C.subTy D C.id))
  → (i : Fin (suc n)) → Graph ν (Raw.single x i)
      (C.subTm (C.extendEnv ν D i) (C.single D v px))
single-arguments {a = a} ν D {v = v} gx px i = St.fin-cases
  (λ i → Graph ν (Raw.single _ i) (C.subTm (C.extendEnv ν D i) (C.single D v px))) i
  (at-value (sym (Application.q-pair C.id v px)) gx)
  (λ j → at-value (sym (C.tm-comp (ν j) (C.wk D) (C.single D v px)
    ∙ cong (C.subTm (ν j)) (Coherence.wk-pair C.id v px) ∙ C.tm-id (ν j))) (variable-term j))

substitute : ∀ {n Γ a} (ν : Environment n Γ) (D : C.Ty Γ a)
  {b : Raw.Raw Nat (suc n)} {t : C.Tm (C.ext Γ D)}
  {x : Raw.Raw Nat n} {v : C.Tm Γ}
  → Graph (C.extendEnv ν D) b t → Graph ν x v
  → (px : C.tyOf v ≡ (a , C.subTy D C.id))
  → Graph ν (Raw.substitute b x) (C.subTm t (C.single D v px))
substitute ν D {x = x} gb gx px = replace ν (Raw.single x) (single-arguments ν D gx px)
  (natural gb (C.single D _ px))

-- The exact original annotated beta redex and its raw substituted body have
-- one source value whenever its ordinary source typing guards are supplied.
-- General native Typ quotation still has to construct those source guards.
beta-reduct : ∀ {n Γ a b} (ν : Environment n Γ) (D : C.Ty Γ a) (E : C.Ty (C.ext Γ D) b)
  {body : Raw.Raw Nat (suc n)} {t : C.Tm (C.ext Γ D)}
  {x : Raw.Raw Nat n} {v : C.Tm Γ}
  → Graph (C.extendEnv ν D) body t → Graph ν x v
  → (pt : C.tyOf t ≡ (b , E)) → (px : C.tyOf v ≡ (a , C.subTy D C.id))
  → Graph ν (Raw.substitute body x)
      (C.app-guarded D E (Lambda.abstraction D t) v (Lambda.classifier D E t pt) px)
beta-reduct ν D E gb gx pt px = at-value
  (sym (Lambda.direct-beta D E _ pt _ px)) (substitute ν D gb gx px)
