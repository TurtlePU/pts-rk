{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchLiteralReadback where

-- Actual original typed Church programs for the structural readback relation.
open import PTSPrelude
import CombinatoryLiteralPatterns as P
import CombinatoryLiteralReadback as L
import CombinatoryLiteralReadbackProofs as LP
import CombinatoryAnnotatedCode as A
import CombinatoryCanonicalCatalogue as Catalogue
import CombinatoryDataTree as Data
import CombinatoryReadbackRules as Rules
import NativeChurchTree as Tree
import NativeChurchRuleMethods as Method
import NativeChurchRuleQuotation as Quote
import NativeTyping as N
import BoundedReduction as R
private variable m n : Nat

index : P.Code n → L.Shape n → Data.Tree
index t F = Rules.judgment (Data.literal t) (L.shape F)

type : (r q : Nat) → P.Code n → L.Shape n → N.Term m
type r q t F = Method.proof-type r q Rules.rules (Tree.encode r (index t F))

sorted : (Γ : N.Context m) (r q : Nat) (t : P.Code n) (F : L.Shape n)
  → N.Typ Γ (type r q t F) (R.U (Method.proof-rank r q Rules.rules))
sorted Γ r q t F = Method.proof-sorted r q Rules.rules (Tree.encode-typed Γ r (index t F))

program : (r q : Nat) {t : P.Code n} {F : L.Shape n} → L.Reads t F → N.Term m
program r q {t} {F} p = Quote.Construction.program r q Rules.rules (index t F) (Rules.represented p)

typed : (Γ : N.Context m) (r q : Nat) {t : P.Code n} {F : L.Shape n}
  (p : L.Reads t F) → N.Typ Γ (program r q p) (type r q t F)
typed Γ r q {t} {F} p = Quote.Construction.program-typed r q Rules.rules (index t F) Γ (Rules.represented p)

head : (r q : Nat) (h : A.CatalogueAtom) → N.Term m
head r q h = program r q (LP.head h)
head-typed : (Γ : N.Context m) (r q : Nat) (h : A.CatalogueAtom)
  → N.Typ Γ (head r q h) (type r q (P.erase (Catalogue.canonical h)) (LP.head-shape h))
head-typed Γ r q h = typed Γ r q (LP.head h)
