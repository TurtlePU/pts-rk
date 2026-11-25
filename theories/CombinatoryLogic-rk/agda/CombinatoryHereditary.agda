{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryHereditary where

-- Executable rank-bounded hereditary substitution on annotated image programs.
-- Function and product bodies are recovered from fixed source spines. The
-- output grammar has no binder constructor and computation reads no proof.
--
-- `nothing` records a malformed image or exhausted rank/structural budget.
-- Typed totality and full annotation canonicity are separate theorems; this
-- module does not claim them. Application annotations are substituted as
-- source data during hereditary traversal, not recursively normalized here.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Nat using (_+_)
open import Cubical.Data.Maybe using (Maybe; just; nothing)
import Cubical.Data.Maybe as Maybe
import CombinatoryPrefixReannotation as Prefix
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryAnnotatedOpening as O
import CombinatoryCanonicalAtoms as Atoms
import CombinatoryCanonicalCatalogue as Catalogue
import CatalogueStages as St
private module T = A.Syntax A.CatalogueAtom
private variable m n : Nat

-- Counts the actual program spine, independently of redundant certificates.
weight : T.Code n → Nat
weight (T.universe i) = 1
weight (T.atom h) = 1
weight (T.var i) = 1
weight (T.application a b D E f x) = suc (weight f + weight x)

record Function (n : Nat) : Set where
  constructor function
  field
    rank : Nat
    domain : T.Code n
    body : T.Code (suc n)

private
  body-at : Nat → T.Code n → Maybe (T.Code (suc n)) → Maybe (Function n)
  body-at a D nothing = nothing
  body-at a D (just b) = just (function a D b)

-- These records are one-layer views of existing combinator spines, never a
-- new recursively bound term representation.
function-view : T.Code n → Maybe (Function n)
function-view (T.application _ _ _ _ (T.atom (A.I1 a)) D) =
  just (function a D (T.var fzero))
function-view (T.application _ _ _ _
  (T.application _ _ _ _ (T.application _ _ _ _ (T.atom (A.base (A.K r a))) T) D) b) =
    just (function a D (T.rename fsuc b))
function-view f@(T.application _ _ _ _ (T.application _ _ _ _
  (T.application _ _ _ _ (T.application _ _ _ _
    (T.application _ _ _ _ (T.atom (A.base (A.S a b c))) D) E) F) g) x) =
      body-at a D (O.unbracket f)
function-view _ = nothing

record Product (n : Nat) : Set where
  constructor product
  field
    domain-rank family-rank : Nat
    domain : T.Code n
    body : T.Code (suc n)

private
  product-at : Nat → Nat → T.Code n → Maybe (T.Code (suc n)) → Maybe (Product n)
  product-at a b D nothing = nothing
  product-at a b D (just E) = just (product a b D E)

product-view : T.Code n → Maybe (Product n)
product-view (T.application _ _ _ _ (T.application _ _ _ _ (T.atom (A.base (A.P a b))) D) F) =
  product-at a b D (O.unbracket F)
product-view _ = nothing

lift : (Fin m → T.Code n) → Fin (suc m) → T.Code (suc n)
lift σ i = St.fin-cases (λ _ → T.Code _) i (T.var fzero) (λ j → T.rename fsuc (σ j))

Operation : Set
Operation = ∀ {m n} → C.Context n → (Fin m → T.Code n) → T.Code m → Maybe (T.Code n)

-- Explicit computation steps make the two induction hypotheses visible to
-- the proof, while the public hereditary function constructs both recursive
-- operations below. No evaluator is supplied by a public caller.
apply : Operation → C.Context n → (a b : Nat) → T.Code n → T.Code n
  → T.Code n → T.Code n → Maybe (T.Code n)
apply lower Γ a b D E f x = Maybe.rec (just (T.application a b D E f x))
  (λ view → lower Γ (O.single x) (Function.body view)) (function-view f)

plain : Operation → Operation → Operation
plain visit lower Γ σ (T.universe i) = just (T.universe i)
plain visit lower Γ σ (T.atom h) = nothing
plain visit lower Γ σ (T.var i) = just (σ i)
plain visit lower Γ σ (T.application a b D E f x) = Prefix.choose (visit Γ σ f)
  (λ f′ → Prefix.choose (visit Γ σ x)
    (λ x′ → apply lower Γ a b (O.replace σ D) (O.replace σ E) f′ x′))

rebuild-function : Operation → C.Context n → (Fin m → T.Code n) → Function m → Maybe (T.Code n)
rebuild-function visit Γ σ (function a D body) = Prefix.choose (visit Γ σ D)
  (λ D′ → Prefix.choose (visit (Atoms.extend Γ a D′) (lift σ) body)
    (λ body′ → just (C.compile-fixed Γ a D′ body′)))

rebuild-product : Operation → C.Context n → (Fin m → T.Code n) → Product m → Maybe (T.Code n)
rebuild-product visit Γ σ (product a b D body) = Prefix.choose (visit Γ σ D)
  (λ D′ → Prefix.choose (visit (Atoms.extend Γ a D′) (lift σ) body)
    (λ body′ → just (Atoms.product Γ a b D′ body′)))

step : Operation → Operation → Operation
step visit lower Γ σ t = Maybe.rec
  (Maybe.rec (plain visit lower Γ σ t) (rebuild-product visit Γ σ) (product-view t))
  (rebuild-function visit Γ σ) (function-view t)

worker : Operation → Nat → Operation
worker lower zero Γ σ t = nothing
worker lower (suc fuel) Γ σ t = step (worker lower fuel) lower Γ σ t

hereditary : Nat → Operation
hereditary zero Γ σ t = worker (λ _ _ _ → nothing) (suc (weight t)) Γ σ t
hereditary (suc r) Γ σ t = worker (hereditary r) (suc (weight t)) Γ σ t

-- Structural traversal of arbitrary annotated input. Each original recursive
-- child is visited once before application, whose explicit domain rank starts
-- hereditary substitution. Generated code is not recursively passed back to
-- this structural traversal.
normalize : C.Context n → T.Code n → Maybe (T.Code n)
normalize Γ (T.universe i) = just (T.universe i)
normalize Γ (T.atom h) = just (T.rename (λ ()) (Catalogue.canonical h))
normalize Γ (T.var i) = just (T.var i)
normalize Γ (T.application a b D E f x) = Prefix.choose (normalize Γ D)
  (λ D′ → Prefix.choose (normalize Γ E)
    (λ E′ → Prefix.choose (normalize Γ f)
      (λ f′ → Prefix.choose (normalize Γ x)
        (λ x′ → apply (hereditary a) Γ a b D′ E′ f′ x′))))
