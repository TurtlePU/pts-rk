{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchLiteralEquality where

-- Rank-indexed Church realization of the COMPLETE literal equality grammar.
-- Equality is an indexed result of a law-bearing handler. This does not assert
-- Leibniz or beta equality of the Church program inhabitants themselves.
open import PTSPrelude
open import FiniteSyntax using (Fin)
import CombinatoryLiteralPatterns as P
import CombinatoryLiteralEquality as Eq
import CombinatoryDataTree as Data
import CombinatoryEqualityRules as Equality
import CombinatoryEqualityCertificates as Certificates
import CombinatoryHeadRules as Rules
import NativeChurchTree as Tree
import NativeChurchRuleMethods as Method
import NativeChurchRuleQuotation as Quote
import NativeChurchRuleFold as Fold
import NativeTelescopeFold as Telescope
import NativeTyping as N
import BoundedReduction as R
private variable s m n : Nat

index : P.Code s → P.Code s → Data.Tree
index t u = Equality.equation (Data.literal t) (Data.literal u)

type : (r q : Nat) → P.Code s → P.Code s → N.Term n
type r q t u = Method.proof-type r q Rules.rules (Tree.encode r (index t u))

sorted : (Γ : N.Context n) (r q : Nat) (t u : P.Code s)
  → N.Typ Γ (type r q t u) (R.U (Method.proof-rank r q Rules.rules))
sorted Γ r q t u = Method.proof-sorted r q Rules.rules (Tree.encode-typed Γ r (index t u))

program : (r q : Nat) {t u : P.Code s} → Eq._≈_ t u → N.Term n
program r q {t} {u} p = Quote.Construction.program r q Rules.rules (index t u) (Certificates.represented p)

typed : (Γ : N.Context n) (r q : Nat) {t u : P.Code s} (p : Eq._≈_ t u)
  → N.Typ Γ (program r q p) (type r q t u)
typed Γ r q {t} {u} p = Quote.Construction.program-typed r q Rules.rules (index t u) Γ (Certificates.represented p)

-- Every inhabitant of this Church type accepts the complete finite handler.
-- The chosen predicate may depend on the full encoded equality judgment.
eliminate : (f motive : N.Term n) (methods : Fin 67 → N.Term n) → N.Term n
eliminate = Fold.fold 67
eliminate-typed : {Γ : N.Context n} (r q : Nat) {t u : P.Code s}
  {f motive : N.Term n} (methods : Fin 67 → N.Term n)
  → N.Typ Γ f (type r q t u) → N.Typ Γ motive (Method.predicate r q)
  → ((i : Fin 67) → N.Typ Γ (methods i) (Method.method r (Rules.rules i) motive))
  → N.Typ Γ (eliminate f motive methods) (R.app motive (Tree.encode r (index t u)))
eliminate-typed r q methods = Fold.typed r q Rules.rules methods

private
  arguments : N.Term n → (Fin 67 → N.Term n) → Fin 68 → N.Term n
  arguments motive methods i = R.caseFin i motive methods

result : (r q : Nat) {t u : P.Code s} → Eq._≈_ t u → (Fin m → N.Term n)
  → N.Term n → (Fin 67 → N.Term n) → N.Term n
result {m = m} r q {t} {u} p σ motive methods =
  R.replace (Telescope.filled (Quote.Construction.telescope r q Rules.rules (index t u) {n = m}) σ (arguments motive methods))
    (Quote.Construction.body r q Rules.rules (index t u) {n = m} (Certificates.represented p))

beta : (r q : Nat) {t u : P.Code s} (p : Eq._≈_ t u) (σ : Fin m → N.Term n)
  (motive : N.Term n) (methods : Fin 67 → N.Term n)
  → R.Steps (eliminate (R.replace σ (program r q p)) motive methods) (result r q p σ motive methods)
beta r q p σ motive methods = Fold.beta r q Rules.rules (Certificates.represented p) σ motive methods
