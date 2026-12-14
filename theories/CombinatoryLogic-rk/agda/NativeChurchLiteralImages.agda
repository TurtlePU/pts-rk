{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchLiteralImages where

-- Concrete native Church realization of the complete literal-image relation.
-- This is the Image component needed by the full equality-rule interface.
open import PTSPrelude
import CombinatoryLiteralPatterns as P
import CombinatoryDataTree as Data
import CombinatoryImageRules as Rules
import NativeChurchTree as Tree
import NativeChurchRuleMethods as Method
import NativeChurchRuleQuotation as Quote
import NativeTyping as N
import BoundedReduction as R
private variable m n : Nat

index : (A f : P.Code n) → P.Code (suc n) → Data.Tree
index A f b = Rules.image-judgment (Data.literal A) (Data.literal f) (Data.literal b)

type : (r q : Nat) (A f : P.Code n) (b : P.Code (suc n)) → N.Term m
type r q A f b = Method.proof-type r q Rules.rules (Tree.encode r (index A f b))

sorted : (Γ : N.Context m) (r q : Nat) (A f : P.Code n) (b : P.Code (suc n))
  → N.Typ Γ (type r q A f b) (R.U (Method.proof-rank r q Rules.rules))
sorted Γ r q A f b = Method.proof-sorted r q Rules.rules (Tree.encode-typed Γ r (index A f b))

program : (r q : Nat) {A f : P.Code n} {b : P.Code (suc n)} → P.Image A f b → N.Term m
program r q {A} {f} {b} im = Quote.Construction.program r q Rules.rules (index A f b) (Rules.represented im)

typed : (Γ : N.Context m) (r q : Nat) {A f : P.Code n} {b : P.Code (suc n)}
  (im : P.Image A f b) → N.Typ Γ (program r q im) (type r q A f b)
typed Γ r q {A} {f} {b} im = Quote.Construction.program-typed r q Rules.rules (index A f b) Γ (Rules.represented im)
