{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryOriginalContexts where

-- A structural source interpretation retains graphs of both the subject and
-- its literal original classifier. Context lookup uses only the actual
-- annotated declarations and graph weakening, never a type-checker oracle.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
import CatalogueStages as St
import StrongCombinatory as C
import NativeTyping as N
import BoundedReduction as Raw
import CombinatoryOriginalGraph as G
import CombinatoryQuotientTypeCodes as Codes
private variable n : Nat
private variable Γ : C.Con

record Typed (ν : G.Environment n Γ) (t A : N.Term n) : Set where
  constructor typed
  field
    rank : Nat
    type : C.Ty Γ rank
    value : C.Tm Γ
    classifier : C.tyOf value ≡ (rank , type)
    subject : G.Graph ν t value
    annotation : G.Graph ν A (Codes.code type)

weaken-graph : {ν : G.Environment n Γ} {r : Nat} (D : C.Ty Γ r)
  {t : N.Term n} {v : C.Tm Γ} → G.Graph ν t v
  → G.Graph (C.extendEnv ν D) (Raw.shift t) (C.subTm v (C.wk D))
weaken-graph {ν = ν} D g = G.rename fsuc (C.extendEnv ν D) (λ _ → refl) (G.natural g (C.wk D))

weaken : {ν : G.Environment n Γ} {r : Nat} (D : C.Ty Γ r) {t A : N.Term n}
  → Typed ν t A → Typed (C.extendEnv ν D) (Raw.shift t) (Raw.shift A)
weaken D h = typed (Typed.rank h) (C.subTy (Typed.type h) (C.wk D)) (C.subTm (Typed.value h) (C.wk D))
  (cong (λ X → C.subRanked X (C.wk D)) (Typed.classifier h))
  (weaken-graph D (Typed.subject h))
  (G.at-value (sym (Codes.code-substitution (Typed.type h) (C.wk D))) (weaken-graph D (Typed.annotation h)))

data Context : {n : Nat} → N.Context n → (Γ : C.Con) → G.Environment n Γ → Set where
  empty : Context N.empty C.empty C.emptyEnv
  extend : {Ξ : N.Context n} {ν : G.Environment n Γ} {r : Nat} {A : N.Term n}
    → Context Ξ Γ ν → (D : C.Ty Γ r) → G.Graph ν A (Codes.code D)
    → Context (N.extend Ξ A) (C.ext Γ D) (C.extendEnv ν D)

fresh : {ν : G.Environment n Γ} {r : Nat} {A : N.Term n}
  (D : C.Ty Γ r) → G.Graph ν A (Codes.code D)
  → Typed (C.extendEnv ν D) (Raw.var fzero) (Raw.shift A)
fresh {r = r} D g = typed r (C.subTy D (C.wk D)) (C.q D)
  (C.qGuard D ∙ λ i → r , C.ty-id (C.subTy D (C.wk D)) i)
  (G.variable-term fzero)
  (G.at-value (sym (Codes.code-substitution D (C.wk D))) (weaken-graph D g))

lookup : {Ξ : N.Context n} {ν : G.Environment n Γ} → Context Ξ Γ ν
  → (i : Fin n) → Typed ν (Raw.var i) (N.lookup Ξ i)
lookup empty ()
lookup (extend {Ξ = Ξ} {ν = ν} c D d) i = St.fin-cases
  (λ i → Typed (C.extendEnv ν D) (Raw.var i) (N.lookup (N.extend Ξ _) i)) i
  (fresh D d) (λ j → weaken D (lookup c j))
