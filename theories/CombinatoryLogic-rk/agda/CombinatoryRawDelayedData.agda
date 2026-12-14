{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryRawDelayedData where

-- Total proof-side expansion of arbitrary delayed data. Substitutions are
-- FINITE lists: identity and weakening truncate at the actual context length.
-- This agrees with the unconditional finite expansion-certificate rules even
-- on malformed fields; it is not a runtime change or a scoping assumption.
open import PTSPrelude
import CombinatoryDataTree as D
open import CombinatoryRawExpansionData
open import CombinatoryRawHeadData using (f3; f4)
import CombinatoryRawAnnotatedData as A
open A using (Terms; nil; cons; f6)

at : Terms → Nat → Term
at nil i = universe zero
at (cons t ts) zero = t
at (cons t ts) (suc i) = at ts i

map : (Term → Term) → Terms → Terms
map f nil = nil
map f (cons t ts) = cons (f t) (map f ts)

identity : Terms → Terms
identity nil = nil
identity (cons A Γ) = cons (free zero) (map (rename suc) (identity Γ))

mutual
  context : D.Tree → Terms
  context (tag0 (f1 Γ)) = A.context Γ
  context (tag1 (f3 Γ r A)) = cons (type A) (context Γ)
  context _ = nil

  type : D.Tree → Term
  type (tag0 (f1 t)) = A.annotated t
  type (tag1 (f1 r)) = universe (number r)
  type (tag2 (f4 a b D F)) = product (type D) (type F)
  type (tag3 (f2 r t)) = term t
  type (tag4 (f3 Δ t σ)) = replace (at (images σ)) (type t)
  type _ = universe zero

  term : D.Tree → Term
  term (tag0 (f1 t)) = A.annotated t
  term (tag1 (f1 r)) = universe (number r)
  term (tag2 z) = free zero
  term (tag3 (f6 a b D F f x)) = application (term f) (term x)
  term (tag4 (f3 Δ t σ)) = replace (at (images σ)) (term t)
  term _ = universe zero

  images : D.Tree → Terms
  images (tag0 (f1 ts)) = A.images ts
  images (tag1 (f1 Γ)) = nil
  images (tag2 (f1 Γ)) = identity (context Γ)
  images (tag3 (f3 Γ r D)) = map (rename suc) (identity (context Γ))
  images (tag4 (f4 r D σ t)) = cons (term t) (images σ)
  images (tag5 (f3 Δ σ τ)) = map (replace (at (images σ))) (images τ)
  images _ = nil

sub : D.Tree → Nat → Term
sub t = at (images t)

raw-at : (ts : D.Tree) (i : Nat) → at (A.raw-list ts) i ≡ tuple ts i
raw-at D.leaf i = refl
raw-at (D.node t ts) zero = refl
raw-at (D.node t ts) (suc i) = raw-at ts i
