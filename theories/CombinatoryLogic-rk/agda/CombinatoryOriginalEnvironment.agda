{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryOriginalEnvironment where

-- Interpret the actual source context certificate built by original typing
-- quotation. The only inputs are ordinary context/variable point laws.
open import PTSPrelude
open import Cubical.Foundations.Prelude using (J; substRefl; subst2)
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as Stages
import StrongCombinatory as C
import CombinatoryOriginalGraph as Graph
import CombinatoryOriginalContexts as Context
import NominalOperations as N
import NominalStructure as Nominal
import NormalizedNaturalModel as Model
import NormalizedFamilies as Families
import NormalizedInference as Inference
import NativeTyping as Native
import NativeAlgebra as Algebra
import NativeSubstitution as Substitution
import BoundedReduction as Raw

cast : {m n : Nat} → m ≡ n → Native.Term m → Native.Term n
cast = subst Native.Term

cast-beta : {m n : Nat} (p : m ≡ n) {t u : Native.Term m}
  → Native.Beta t u → Native.Beta (cast p t) (cast p u)
cast-beta {m} p = J (λ n p → {t u : Native.Term m}
  → Native.Beta t u → Native.Beta (cast p t) (cast p u))
  (λ {t} {u} h → subst2 Native.Beta
    (sym (substRefl {B = Native.Term} t))
    (sym (substRefl {B = Native.Term} u)) h) p

cast-context : {m n : Nat} → m ≡ n → Native.Context m → Native.Context n
cast-context = subst Native.Context

cast-typed : {m n : Nat} (p : m ≡ n) {Γ : Native.Context m} {t A : Native.Term m}
  → Native.Typ Γ t A → Native.Typ (cast-context p Γ) (cast p t) (cast p A)
cast-typed {m} p = J (λ n p → {Γ : Native.Context m} {t A : Native.Term m}
  → Native.Typ Γ t A → Native.Typ (cast-context p Γ) (cast p t) (cast p A))
  (λ {Γ} {t} {A} h → subst (λ z → Native.Typ (fst z) (fst (snd z)) (snd (snd z)))
    (sym (cong₂ _,_ (substRefl {B = Native.Context} Γ)
      (cong₂ _,_ (substRefl {B = Native.Term} t) (substRefl {B = Native.Term} A)))) h) p

cast-wf : {m n : Nat} (p : m ≡ n) {Γ : Native.Context m}
  → Native.WellFormed Γ → Native.WellFormed (cast-context p Γ)
cast-wf {m} p = J (λ n p → {Γ : Native.Context m}
  → Native.WellFormed Γ → Native.WellFormed (cast-context p Γ))
  (λ {Γ} h → subst Native.WellFormed (sym (substRefl {B = Native.Context} Γ)) h) p

cast-normal : {m n : Nat} (p : m ≡ n) {t : Native.Term m}
  → Raw.Normal t → Raw.Normal (cast p t)
cast-normal {m} p = J (λ n p → {t : Native.Term m} → Raw.Normal t → Raw.Normal (cast p t))
  (λ {t} h → subst Raw.Normal (sym (substRefl {B = Native.Term} t)) h) p

cast-extend : {m n : Nat} (p : m ≡ n) (Γ : Native.Context m) (A : Native.Term m)
  → cast-context (cong suc p) (Native.extend Γ A) ≡ Native.extend (cast-context p Γ) (cast p A)
cast-extend {m} p Γ A = J
  (λ n p → cast-context (cong suc p) (Native.extend Γ A) ≡ Native.extend (cast-context p Γ) (cast p A))
  (substRefl {B = Native.Context} (Native.extend Γ A)
    ∙ cong₂ Native.extend (sym (substRefl {B = Native.Context} Γ)) (sym (substRefl {B = Native.Term} A))) p

-- Original context conversion, constructed as a typed identity substitution.
extend-identity : ∀ {n r} {Γ Δ : Native.Context n} {A D : Native.Term n}
  → ((i : Fin n) → Native.Typ Δ (Raw.var i) (Native.lookup Γ i))
  → Native.Typ Δ A (Raw.U r) → Native.Beta A D
  → (i : Fin (suc n))
  → Native.Typ (Native.extend Δ D) (Raw.var i) (Native.lookup (Native.extend Γ A) i)
extend-identity {Γ = Γ} {Δ} {A} {D} σ hA beta i = Stages.fin-cases
  (λ i → Native.Typ (Native.extend Δ D) (Raw.var i) (Native.lookup (Native.extend Γ A) i)) i
  (Native.conversion (Native.lookup-var fzero) (Substitution.weakening hA)
    (Algebra.beta-rename fsuc (Native.beta-sym beta)))
  (λ j → Substitution.weakening (σ j))

private
  cast-fresh : {m n : Nat} (p : m ≡ n)
    → cast (cong suc p) (Raw.var fzero) ≡ Raw.var fzero
  cast-fresh {m} p = J (λ n p → cast (cong suc p) (Raw.var fzero) ≡ Raw.var fzero)
    (substRefl {B = Native.Term} {x = suc m} (Raw.var fzero)) p

  cast-shift : {m n : Nat} (p : m ≡ n) (t : Native.Term m)
    → cast (cong suc p) (Raw.shift t) ≡ Raw.shift (cast p t)
  cast-shift {m} p t = J (λ n p → cast (cong suc p) (Raw.shift t) ≡ Raw.shift (cast p t))
    (substRefl {B = Native.Term} {x = suc m} (Raw.shift t)
      ∙ cong Raw.shift (sym (substRefl {B = Native.Term} {x = m} t))) p

  cast-replace : ∀ {k m n} (p : m ≡ n) (σ : Fin k → Native.Term m) (t : Native.Term k)
    → cast p (Raw.replace σ t) ≡ Raw.replace (λ i → cast p (σ i)) t
  cast-replace {m = m} p σ t = J
    (λ n p → cast p (Raw.replace σ t) ≡ Raw.replace (λ i → cast p (σ i)) t)
    (substRefl {B = Native.Term} (Raw.replace σ t)
      ∙ cong (λ ρ → Raw.replace ρ t) (funExt (λ i → sym (substRefl {B = Native.Term} (σ i))))) p

module Interpret
  (Relation : C.Con → N.Con → Set)
  (type : ∀ {Γ r} (γ : N.Con) → Relation Γ γ → C.Ty Γ r → N.Ty γ r)
  (term : ∀ {Γ} (γ : N.Con) → Relation Γ γ → C.Tm Γ → N.Tm γ)
  (empty-image : Relation C.empty N.ε)
  (extend-image : ∀ {Γ r} (γ : N.Con) (w : Relation Γ γ) (D : C.Ty Γ r)
    → Relation (C.ext Γ D) (N.ext γ (type γ w D)))
  (fresh : ∀ {Γ r} (γ : N.Con) (w : Relation Γ γ) (D : C.Ty Γ r)
    → Nominal.body (term (N.ext γ (type γ w D)) (extend-image γ w D) (C.q D))
      ≡ Raw.var fzero)
  (old : ∀ {Γ r} (γ : N.Con) (w : Relation Γ γ) (D : C.Ty Γ r) (t : C.Tm Γ)
    → Nominal.body (term (N.ext γ (type γ w D)) (extend-image γ w D) (C.subTm t (C.wk D)))
      ≡ Raw.shift (Nominal.body (term γ w t))) where

  Env : C.Con → Set
  Env Γ = Σ N.Con (Relation Γ)

  environment : ∀ {n Γ} {Ξ : Native.Context n} {ν : Graph.Environment n Γ}
    → Context.Context Ξ Γ ν → Env Γ
  environment Context.empty = N.ε , empty-image
  environment (Context.extend c D d) = N.ext γ (type γ w D) , extend-image γ w D
    where
    γ = fst (environment c)
    w = snd (environment c)

  scope : ∀ {n Γ} {Ξ : Native.Context n} {ν : Graph.Environment n Γ}
    (c : Context.Context Ξ Γ ν) → Model.length (N.rawCon (fst (environment c))) ≡ n
  scope Context.empty = refl
  scope (Context.extend c D d) = cong suc (scope c)

  subject : ∀ {n Γ} {Ξ : Native.Context n} {ν : Graph.Environment n Γ}
    (c : Context.Context Ξ Γ ν) → C.Tm Γ → Native.Term n
  subject c t = cast (scope c) (Nominal.body (term (fst (environment c)) (snd (environment c)) t))

  variables : ∀ {n Γ} {Ξ : Native.Context n} {ν : Graph.Environment n Γ}
    (c : Context.Context Ξ Γ ν) (i : Fin n) → subject c (ν i) ≡ Raw.var i
  variables Context.empty ()
  variables (Context.extend {ν = ν} c D d) i = Stages.fin-cases
    (λ i → subject (Context.extend c D d) (C.extendEnv ν D i) ≡ Raw.var i) i here there
    where
    γ = fst (environment c)
    w = snd (environment c)
    here : subject (Context.extend c D d) (C.q D) ≡ Raw.var fzero
    here = cong (cast (cong suc (scope c))) (fresh γ w D) ∙ cast-fresh (scope c)
    there : (j : Fin _) → subject (Context.extend c D d) (C.subTm (ν j) (C.wk D)) ≡ Raw.var (fsuc j)
    there j = cong (cast (cong suc (scope c))) (old γ w D (ν j))
      ∙ cast-shift (scope c) (Nominal.body (term γ w (ν j))) ∙ cong Raw.shift (variables c j)

  replacement : ∀ {n Γ} {Ξ : Native.Context n} {ν : Graph.Environment n Γ}
    (c : Context.Context Ξ Γ ν) (t : Native.Term n)
    → cast (scope c) (Raw.replace
        (λ i → Nominal.body (term (fst (environment c)) (snd (environment c)) (ν i))) t) ≡ t
  replacement {ν = ν} c t = cast-replace (scope c)
      (λ i → Nominal.body (term (fst (environment c)) (snd (environment c)) (ν i))) t
    ∙ cong (λ σ → Raw.replace σ t) (funExt (variables c)) ∙ Algebra.replace-id t

  context : ∀ {n Γ} {Ξ : Native.Context n} {ν : Graph.Environment n Γ}
    (c : Context.Context Ξ Γ ν) → Native.Context n
  context c = cast-context (scope c) (Model.context (N.rawCon (fst (environment c))))

  wellformed : ∀ {n Γ} {Ξ : Native.Context n} {ν : Graph.Environment n Γ}
    (c : Context.Context Ξ Γ ν) → Native.WellFormed (context c)
  wellformed c = cast-wf (scope c) (Model.wellformed (N.rawCon (fst (environment c))))

  type-code : ∀ {n Γ r} {Ξ : Native.Context n} {ν : Graph.Environment n Γ}
    (c : Context.Context Ξ Γ ν) → C.Ty Γ r → Native.Term n
  type-code c D = cast (scope c) (Nominal.code (type (fst (environment c)) (snd (environment c)) D))

  context-extension : ∀ {n Γ r} {Ξ : Native.Context n} {ν : Graph.Environment n Γ}
    (c : Context.Context Ξ Γ ν) (D : C.Ty Γ r) {A : Native.Term n}
    (d : Graph.Graph ν A _) → context (Context.extend c D d) ≡ Native.extend (context c) (type-code c D)
  context-extension c D d = cast-extend (scope c)
    (Model.context (N.rawCon (fst (environment c))))
    (Nominal.code (type (fst (environment c)) (snd (environment c)) D))

  normal-type : ∀ {n Γ r} {Ξ : Native.Context n} {ν : Graph.Environment n Γ}
    (c : Context.Context Ξ Γ ν) (D : C.Ty Γ r) → Raw.Normal (type-code c D)
  normal-type c D = cast-normal (scope c)
    (Families.normal (N.rawTy (type (fst (environment c)) (snd (environment c)) D)))

  normal-subject : ∀ {n Γ} {Ξ : Native.Context n} {ν : Graph.Environment n Γ}
    (c : Context.Context Ξ Γ ν) (t : C.Tm Γ) → Raw.Normal (subject c t)
  normal-subject c t = cast-normal (scope c)
    (Inference.body-normal (N.rawTm (term (fst (environment c)) (snd (environment c)) t)))
