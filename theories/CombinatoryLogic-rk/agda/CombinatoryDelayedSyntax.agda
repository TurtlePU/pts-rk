{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryDelayedSyntax where

-- Finite binder-free operation data for the natural-model interface.
-- The old annotated code/finite-image carriers are leaves. Substitution
-- operations remain explicit; no native evaluator is hidden in an encoding.
-- Dependent Pi is a TYPE constructor. There is no term lambda constructor.
open import PTSPrelude
import CombinatoryAnnotatedCode as A
import CombinatoryIntrinsicCertificates as Old
import CombinatoryIntrinsicRuleProofs as Index
import CombinatoryDataTree as D
private module Code = A.Syntax A.CatalogueAtom
private variable n m l : Nat

mutual
  data Context : Nat → Set where
    base : Old.Context n → Context n
    extend : Context n → Nat → Type n → Context (suc n)
  data Type : Nat → Set where
    base : Code.Code n → Type n
    universe : Nat → Type n
    product : (a b : Nat) → Type n → Type (suc n) → Type n
    decode : Nat → Term n → Type n
    action : Context m → Type m → Substitution n m → Type n
  data Term : Nat → Set where
    base : Code.Code n → Term n
    universe : Nat → Term n
    newest : Term (suc n)
    application : (a b : Nat) → Type n → Type (suc n) → Term n → Term n → Term n
    action : Context m → Term m → Substitution n m → Term n
  data Substitution : Nat → Nat → Set where
    base : Old.Images n m → Substitution n m
    empty : Context n → Substitution n zero
    identity : Context n → Substitution n n
    weakening : Context n → Nat → Type n → Substitution (suc n) n
    pair : Nat → Type m → Substitution n m → Term n → Substitution n (suc m)
    compose : Context m → Substitution n m → Substitution m l → Substitution n l

empty-context : Context zero
empty-context = Context.base Old.empty
singleton : (Γ : Context n) (a : Nat) (A : Type n) (t : Term n) → Substitution n (suc n)
singleton Γ a A t = Substitution.pair a A (Substitution.identity Γ) t

fields5 : D.Tree → D.Tree → D.Tree → D.Tree → D.Tree → D.Tree
fields5 a b c d e = D.node a (D.field4 b c d e)
fields6 : D.Tree → D.Tree → D.Tree → D.Tree → D.Tree → D.Tree → D.Tree
fields6 a b c d e f = D.node a (fields5 b c d e f)
mutual
  context : Context n → D.Tree
  context (Context.base Γ) = D.tag 0 (D.field1 (Index.context Γ))
  context (Context.extend Γ r A) = D.tag 1 (D.field3 (context Γ) (D.number r) (type A))
  type : Type n → D.Tree
  type (Type.base A) = D.tag 0 (D.field1 (D.annotated A))
  type (Type.universe r) = D.tag 1 (D.field1 (D.number r))
  type (Type.product a b A B) = D.tag 2 (D.field4 (D.number a) (D.number b) (type A) (type B))
  type (Type.decode r t) = D.tag 3 (D.field2 (D.number r) (term t))
  type (Type.action Δ A σ) = D.tag 4 (D.field3 (context Δ) (type A) (substitution σ))
  term : Term n → D.Tree
  term (Term.base t) = D.tag 0 (D.field1 (D.annotated t))
  term (Term.universe r) = D.tag 1 (D.field1 (D.number r))
  term Term.newest = D.tag 2 D.leaf
  term (Term.application a b A B f x) = D.tag 3
    (fields6 (D.number a) (D.number b) (type A) (type B) (term f) (term x))
  term (Term.action Δ t σ) = D.tag 4 (D.field3 (context Δ) (term t) (substitution σ))
  substitution : Substitution n m → D.Tree
  substitution (Substitution.base σ) = D.tag 0 (D.field1 (Index.images σ))
  substitution (Substitution.empty Γ) = D.tag 1 (D.field1 (context Γ))
  substitution (Substitution.identity Γ) = D.tag 2 (D.field1 (context Γ))
  substitution (Substitution.weakening Γ r A) = D.tag 3 (D.field3 (context Γ) (D.number r) (type A))
  substitution (Substitution.pair r A σ t) = D.tag 4 (D.field4 (D.number r) (type A) (substitution σ) (term t))
  substitution (Substitution.compose Δ σ τ) = D.tag 5 (D.field3 (context Δ) (substitution σ) (substitution τ))
