{-# OPTIONS --cubical --safe --guardedness #-}
module NativeLiteralSProductMetadata where

open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import NativeLiteralPrograms as P
import NativeLiteralCatalogue as At
import NativeLiteralProductFamily as Product
import NativeLiteralSProductFirstTable as First
import NativeLiteralConstantDomain as CD
import NativeTyping as N
import NativeLeibniz as L
import DependentCombinatoryReadback as Read
import BoundedReduction as R

sort₂ : Nat → Nat → Nat → N.Term zero
sort₂ a b e = R.pi (R.U a) (R.pi (R.pi (R.var fzero) (R.U b)) (R.U e))
sort₂-typed : (a b e : Nat) → N.Typ N.empty (sort₂ a b e) (R.U (max 1 (max (suc (suc a)) zero)))
sort₂-typed a b e = N.product (N.universe a)
  (N.product (N.product (N.lookup-var fzero) (N.universe b)) (N.universe e))
folded : Nat → Nat → N.Term zero → N.Term zero
folded a b t = R.lam (R.U a) (R.pi (R.pi (R.var fzero) (R.U b))
  (R.app (R.app (R.shift (R.shift t)) (R.var (fsuc fzero))) (R.var fzero)))
folded-steps : (a b : Nat) {t u : N.Term zero} → R.Steps t u
  → R.Steps (folded a b t) (folded a b u)
folded-steps a b p = R.steps-lam R.done (R.steps-pi R.done
  (R.steps-app (R.steps-app (Read.rename-steps fsuc (Read.rename-steps fsuc p)) R.done) R.done))

module Fold (a b e : Nat) (t : P.Code zero) where
  code = Product.Instance.code zero (suc a) e (P.universe a) (P.atom (At.I6 a b)) t
  typed : N.Typ N.empty (P.expand t) (sort₂ a b e)
    → N.Typ N.empty (P.expand code) (L.arrow (R.U a) (R.U (max (suc (suc a)) e)))
  typed ht = Product.Instance.typed zero (suc a) e (P.universe a) (P.atom (At.I6 a b)) t
    (N.universe a) (At.scheme-typed N.empty (At.I6 a b))
    (N.conversion ht (N.product (N.universe a)
      (N.product (N.application (At.scheme-typed _ (At.I6 a b)) (N.lookup-var fzero)) (N.universe e)))
      (CD.beta-rounds 2 refl))
  forward : {u : N.Term zero} → R.Steps (P.expand t) u → R.Steps (P.expand code) (folded a b u)
  forward p = R.steps-trans
    (Product.Instance.forward zero (suc a) e (P.universe a) (P.atom (At.I6 a b)) t)
    (R.steps-trans (R.steps-lam R.done (R.steps-pi (R.next R.beta R.done) R.done)) (folded-steps a b p))

data Tag : Set where
  main : Tag
  c-sort f-sort g-sort : Nat → Tag

module Data (a b : Nat) where
  rank : Tag → Nat
  rank main = First.Indices.r2 a b
  rank (c-sort r) = First.Indices.m32 a b
  rank (f-sort r) = First.Indices.m42 a b
  rank (g-sort r) = First.Indices.m52 a b
  tag : Tag → First.Prefix
  tag main = First.s4
  tag (c-sort r) = First.s11 r
  tag (f-sort r) = First.s15 r
  tag (g-sort r) = First.s20 r

module Table (a b c : Nat) where
  source-typed : (k : Tag) → N.Typ N.empty (P.expand (First.Build.code a b c (Data.tag a b k))) (sort₂ a b (Data.rank a b k))
  source-typed main = N.conversion (First.Build.typed a b c First.s4)
    (sort₂-typed a b (Data.rank a b main)) (CD.beta-rounds 16 refl)
  source-typed (c-sort r) = N.conversion (First.Build.typed a b c (First.s11 r))
    (sort₂-typed a b (Data.rank a b (c-sort r))) (CD.beta-rounds 16 refl)
  source-typed (f-sort r) = N.conversion (First.Build.typed a b c (First.s15 r))
    (sort₂-typed a b (Data.rank a b (f-sort r))) (CD.beta-rounds 16 refl)
  source-typed (g-sort r) = N.conversion (First.Build.typed a b c (First.s20 r))
    (sort₂-typed a b (Data.rank a b (g-sort r))) (CD.beta-rounds 16 refl)

module Build (a b c : Nat) (k : Tag) where
  e = Data.rank a b k
  tag = Data.tag a b k
  code = Fold.code a b e (First.Build.code a b c tag)
  typed = Fold.typed a b e (First.Build.code a b c tag) (Table.source-typed a b c k)
  normal = folded a b (First.Build.normal a b c tag)
  forward : R.Steps (P.expand code) normal
  forward = Fold.forward a b e (First.Build.code a b c tag) (First.Build.forward a b c tag)
