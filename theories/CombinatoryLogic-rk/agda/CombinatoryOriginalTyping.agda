{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryOriginalTyping where

-- Structural quotation of the six original rules, retaining the literal
-- classifier graph. The separate comparison input must be instantiated
-- from faithful represented readout before this is a completeness result.
open import PTSPrelude
import NativeTyping as N
import BoundedReduction as Raw
import StrongCombinatory as C
import CombinatoryOriginalGraph as G
import CombinatoryOriginalContexts as Context
import CombinatoryOriginalConstructors as Constructors
import CombinatoryOriginalViews as Views
import CombinatoryOriginalAlignment as Alignment
import CombinatoryQuotientTypeCodes as Codes

Comparison : Set
Comparison = ∀ {n Γ} {Ξ : N.Context n} {ν : G.Environment n Γ}
  → Context.Context Ξ Γ ν → (D E : C.RankedTy Γ)
  → {A B : N.Term n} → G.Graph ν A (Codes.code (snd D))
  → G.Graph ν B (Codes.code (snd E)) → N.Beta A B → D ≡ E

module Quote (labels : Alignment.UniverseLabels) (compare : Comparison) where
  private module Separated = Alignment.Separated labels

  form : ∀ {n Γ} {ν : G.Environment n Γ} {A : N.Term n} {a : Nat}
    → Context.Typed ν A (Raw.U a) → Constructors.Form ν A a
  form {a = a} h = Constructors.from-code a (Context.Typed.value h)
    (Context.Typed.classifier h ∙ Separated.ranked-code-injective
      (Context.Typed.rank h , Context.Typed.type h) (zero , C.U a)
      (Views.universe (Context.Typed.annotation h) ∙ sym (Codes.code-universe a)))
    (Context.Typed.subject h)

  typing : ∀ {n Γ} {Ξ : N.Context n} {ν : G.Environment n Γ} {t A : N.Term n}
    → Context.Context Ξ Γ ν → N.Typ Ξ t A → Context.Typed ν t A
  typing c (N.universe i) = Constructors.universe i
  typing c (N.lookup-var i) = Context.lookup c i
  typing c (N.product hA hB) =
    let D = form (typing c hA)
        E = form (typing (Context.extend c (Constructors.Form.type D) (Constructors.Form.graph D)) hB)
    in Constructors.product D E
  typing c (N.abstraction hA ht) =
    let D = form (typing c hA)
        t = typing (Context.extend c (Constructors.Form.type D) (Constructors.Form.graph D)) ht
    in Constructors.abstraction D t
  typing c (N.application hf hx) =
    let f = typing c hf
        x = typing c hx
        v = Views.product (Context.Typed.annotation f)
        a = Views.ProductView.domain-rank v
        b = Views.ProductView.family-rank v
        D = Views.ProductView.domain v
        E = Views.ProductView.family v
        gD = Views.ProductView.domain-graph v
        gE = Views.ProductView.family-graph v
        pf = Context.Typed.classifier f ∙ Separated.ranked-code-injective
          (Context.Typed.rank f , Context.Typed.type f) (max (suc a) b , C.Pi D E)
          (Views.ProductView.value v)
        px = Context.Typed.classifier x ∙ compare c
          (Context.Typed.rank x , Context.Typed.type x) (a , D)
          (Context.Typed.annotation x) gD N.beta-refl
    in Constructors.application (Constructors.form D gD) (Constructors.form E gE)
      (Context.Typed.value f) (Context.Typed.value x) pf px
      (Context.Typed.subject f) (Context.Typed.subject x)
  typing c (N.conversion ht hB beta) =
    let t = typing c ht
        B = form (typing c hB)
        p = compare c (Context.Typed.rank t , Context.Typed.type t)
          (_ , Constructors.Form.type B) (Context.Typed.annotation t) (Constructors.Form.graph B) beta
    in Context.typed _ (Constructors.Form.type B) (Context.Typed.value t)
      (Context.Typed.classifier t ∙ p) (Context.Typed.subject t) (Constructors.Form.graph B)

  context : ∀ {n} {Ξ : N.Context n} → N.WellFormed Ξ
    → Σ C.Con (λ Γ → Σ (G.Environment n Γ) (Context.Context Ξ Γ))
  context N.wf-empty = C.empty , C.emptyEnv , Context.empty
  context (N.wf-extend wf hA) =
    let c = context wf
        D = form (typing (snd (snd c)) hA)
    in C.ext (fst c) (Constructors.Form.type D) ,
      C.extendEnv (fst (snd c)) (Constructors.Form.type D) ,
      Context.extend (snd (snd c)) (Constructors.Form.type D) (Constructors.Form.graph D)
