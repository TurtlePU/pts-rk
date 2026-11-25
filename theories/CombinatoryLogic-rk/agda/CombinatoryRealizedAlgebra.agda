{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRealizedAlgebra where

-- Source semantics indexed by the exact annotated subject/classifier codes.
-- These small records retain the open-body certificates needed by forward
-- hereditary computation. Their constructors use only the independent source.
open import PTSPrelude
open import FiniteSyntax using (Fin)
import StrongCombinatory as C
import AnnotatedCombinatorySource as A
import CombinatoryAnnotatedBracket as Compiler
import CombinatoryCanonicalAtoms as Programs
import CombinatoryProductCorrectness as ProductProof
import CombinatoryBracketCorrectness as Bracket
import CombinatoryRealizationSubstitution as Substitution
import CombinatoryAnnotatedOpening as Opening
import CombinatoryRealizedBeta as Beta
import CombinatoryAbstraction as Abstract
import CombinatoryTransport as Transport
import CombinatoryRealizationUnique as Unique
import CombinatoryLogical as L
private module S = A.CatalogueSource

record Type {n : Nat} (Ω : S.Context n) (r : Nat) (code : S.Code n) : Set where
  constructor type
  field
    value : C.Tm (S.world Ω)
    realizes : S.Realizes Ω code value
    sorted : C.tyOf value ≡ (zero , C.U r)

decode : ∀ {n r} {Ω : S.Context n} {code : S.Code n} → Type Ω r code → C.Ty (S.world Ω) r
decode {r = r} T = C.El r (Type.value T) (Type.sorted T)

record Term {n r : Nat} {Ω : S.Context n} {code : S.Code n}
  (T : Type Ω r code) (subject : S.Code n) : Set where
  constructor term
  field
    value : C.Tm (S.world Ω)
    realizes : S.Realizes Ω subject value
    typed : C.tyOf value ≡ (r , decode T)

extend : ∀ {n r} {Ω : S.Context n} {code : S.Code n} → Type Ω r code → S.Context (suc n)
extend {r = r} {Ω} {code} T = S.extend Ω r code (Type.value T) (Type.realizes T) (Type.sorted T)

universe : ∀ {n} {Ω : S.Context n} (i : Nat) → Type Ω zero (S.universe i)
universe i = type (C.univ i) (S.universe-code i) refl

as-code : ∀ {n r} {Ω : S.Context n} {code : S.Code n}
  (T : Type Ω r code) → Term (universe {Ω = Ω} r) code
as-code {r = r} T = term (Type.value T) (Type.realizes T)
  (Type.sorted T ∙ λ i → zero , sym (C.El-univ r) i)

as-type : ∀ {n r} {Ω : S.Context n} {code : S.Code n}
  → Term (universe {Ω = Ω} r) code → Type Ω r code
as-type {r = r} t = type (Term.value t) (Term.realizes t)
  (Term.typed t ∙ λ i → zero , C.El-univ r i)

-- Canonical classifier-code equality is sufficient for conversion. This
-- does not cancel an arbitrary equality between source Pi types.
type-equal : ∀ {n r} {Ω : S.Context n} {D E : S.Code n}
  (A : Type Ω r D) (B : Type Ω r E) → D ≡ E → decode A ≡ decode B
type-equal {r = r} A B p = L.El-cong r
  (Unique.Catalogue.along (Type.realizes A) (Type.realizes B) p) (Type.sorted A) (Type.sorted B)

convert : ∀ {n r} {Ω : S.Context n} {D E t : S.Code n}
  {A : Type Ω r D} (B : Type Ω r E) → D ≡ E → Term A t → Term B t
convert {A = A} B p t = term (Term.value t) (Term.realizes t)
  (Term.typed t ∙ λ i → _ , type-equal A B p i)

module Product {n a b : Nat} {Ω : S.Context n} {D : S.Code n}
  (A : Type Ω a D) {body : S.Code (suc n)} (B : Type (extend A) b body) where
  private
    module Proof = ProductProof.Product Ω a b D (Type.value A) (Type.realizes A) (Type.sorted A)
      body (Type.value B) (Type.realizes B) (Type.sorted B)
    module Compile = Bracket.InContext Ω a D (Type.value A) (Type.realizes A) (Type.sorted A)

  product : Type Ω (max (suc a) b) (Programs.product (S.declaration Ω) a b D body)
  product = type Proof.value Proof.realizes Proof.sorted
  decoded : decode product ≡ C.Pi (decode A) (decode B)
  decoded = Proof.decoded

  function : ∀ {t : S.Code (suc n)} → Term B t
    → Term product (Compiler.compile-fixed (S.declaration Ω) a D t)
  function t =
    let compiled = Compile.compile (Term.realizes t)
    in term (Compile.Result.value compiled) (Compile.Result.realizes compiled)
      (Compile.Result.sorted compiled ∙ cong (Bracket.abstract-type (decode A)) (Term.typed t)
        ∙ λ i → max (suc a) b , sym decoded i)

module Instantiate {n a b : Nat} {Ω : S.Context n} {D : S.Code n}
  (A : Type Ω a D) {body : S.Code (suc n)} (B : Type (extend A) b body)
  {x : S.Code n} (argument : Term A x) where
  private
    module Single = Substitution.Single Ω a D (Type.value A) (Type.realizes A) (Type.sorted A)
      x (Term.value argument) (Term.realizes argument) (Term.typed argument)

  substitution : C.Sub (S.world Ω) (S.world (extend A))
  substitution = Single.substitution
  instantiate : Type Ω b (Opening.replace (Opening.single x) body)
  instantiate = type (C.subTm (Type.value B) substitution) (Single.realizes (Type.realizes B))
    (cong (λ X → C.subRanked X substitution) (Type.sorted B)
      ∙ λ i → zero , C.U-sub b substitution i)
  decoded : decode instantiate ≡ C.subTy (decode B) substitution
  decoded = sym (C.El-sub b (Type.value B) (Type.sorted B) substitution (Type.sorted instantiate))

  -- The exact function branch before recursive normalization. All four
  -- original body annotations are substituted by Opening.apply.
  contract : {t : S.Code (suc n)} (body-term : Term B t)
    → Term instantiate (Opening.apply (Compiler.compile-fixed (S.declaration Ω) a D t) x)
  contract {t} body-term = term Computation.result Computation.realizes
    (Computation.sorted ∙ λ i → b , sym decoded i)
    where
    module Computation = Beta.Compiled Ω a b D (Type.value A) (Type.realizes A) (Type.sorted A)
      t (Term.value body-term) (Term.realizes body-term) (decode B) (Term.typed body-term)
      x (Term.value argument) (Term.realizes argument) (Term.typed argument)

  module Apply {f : S.Code n} (function : Term (Product.product A B) f) where
    private
      module Compile = Bracket.InContext Ω a D (Type.value A) (Type.realizes A) (Type.sorted A)
      compiled-family = Compile.compile (Type.realizes B)
      family : C.Tm (S.world Ω)
      family = Compile.Result.value compiled-family
      family-typed : C.tyOf family ≡ (suc a , C.Pi (decode A) (C.U b))
      family-typed = Compile.Result.sorted compiled-family
        ∙ cong (Bracket.abstract-type (decode A)) (Type.sorted B)
      module Family = Abstract.Family a b (Type.value A) (Type.sorted A)
        (Type.value B) (Type.sorted B) family family-typed (Compile.Result.law compiled-family)
      function-typed : C.tyOf (Term.value function) ≡ (max (suc a) b , C.Pi (decode A)
        (L.productFamily a b (Type.value A , Type.sorted A) (family , family-typed)))
      function-typed = Term.typed function
        ∙ (λ i → max (suc a) b , Product.decoded A B i)
        ∙ (λ i → max (suc a) b , C.Pi (decode A) (sym Family.decoded i))
    opened-family : C.Ty (C.ext (S.world Ω) (decode A)) b
    opened-family = L.productFamily a b (Type.value A , Type.sorted A) (family , family-typed)
    family-decoded : opened-family ≡ decode B
    family-decoded = Family.decoded
    application : C.Ap (Term.value function) (Term.value argument)
    application = C.makeAp (decode A)
      (L.productFamily a b (Type.value A , Type.sorted A) (family , family-typed))
      function-typed (Term.typed argument)
    applied : Term instantiate
      (S.application a b D (Compiler.compile-fixed (S.declaration Ω) a D body) f x)
    applied = term (C.runAp application)
      (S.application-code a b (Type.realizes A) (Compile.Result.realizes compiled-family)
        (Term.realizes function) (Term.realizes argument) (Type.sorted A) family-typed
        function-typed (Term.typed argument))
      ((λ i → b , C.subTy (Family.decoded i) substitution)
        ∙ λ i → b , sym decoded i)

  application : {f : S.Code n} → Term (Product.product A B) f
    → Term instantiate (S.application a b D (Compiler.compile-fixed (S.declaration Ω) a D body) f x)
  application = Apply.applied

  beta : {t : S.Code (suc n)} (body-term : Term B t)
    → Term.value (application (Product.function A B body-term)) ≡ Term.value (contract body-term)
  beta {t} body-term = Transport.runAp-cong
    (Apply.application (Product.function A B body-term)) Computation.application refl refl
    (Transport.annotation-path refl (Apply.family-decoded (Product.function A B body-term)))
    where
    module Computation = Beta.Compiled Ω a b D (Type.value A) (Type.realizes A) (Type.sorted A)
      t (Term.value body-term) (Term.realizes body-term) (decode B) (Term.typed body-term)
      x (Term.value argument) (Term.realizes argument) (Term.typed argument)


-- Source action for the exact all-child replacement data. The supplied
-- environment consists of actual realized images of source variables.
module Reindex {n m : Nat} (Ω : S.Context n) (Ψ : S.Context m)
  (ρ : Fin n → S.Code m) (σ : C.Sub (S.world Ψ) (S.world Ω))
  (variables : (i : Fin n) → S.Realizes Ψ (ρ i) (C.subTm (S.environment Ω i) σ)) where
  type-action : ∀ {r D} → Type Ω r D → Type Ψ r (Opening.replace ρ D)
  type-action {r} A = type (C.subTm (Type.value A) σ)
    (Substitution.replace-realizes Ω Ψ ρ σ variables (Type.realizes A))
    (cong (λ T → C.subRanked T σ) (Type.sorted A) ∙ λ i → zero , C.U-sub r σ i)

  decoded-action : ∀ {r D} (A : Type Ω r D) → decode (type-action A) ≡ C.subTy (decode A) σ
  decoded-action {r} A = sym (C.El-sub r (Type.value A) (Type.sorted A) σ (Type.sorted (type-action A)))

  term-action : ∀ {r D t} {A : Type Ω r D} → Term A t → Term (type-action A) (Opening.replace ρ t)
  term-action {r} {A = A} t = term (C.subTm (Term.value t) σ)
    (Substitution.replace-realizes Ω Ψ ρ σ variables (Term.realizes t))
    (cong (λ T → C.subRanked T σ) (Term.typed t) ∙ λ i → r , sym (decoded-action A) i)
