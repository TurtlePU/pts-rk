{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchLiteralRealization where

-- Literal source equality is realized in the selected native tree setoid.
-- Its proof is the actual Church constructor program, with original conversion
-- relating the two literal presentations of the encoded equality index.
open import PTSPrelude
import CombinatoryLiteralPatterns as P
import CombinatoryLiteralEquality as Eq
import CombinatoryDataTree as Data
import CombinatoryHeadRules as Rules
open import CombinatoryImageRules using ([]; _∷_; lookup)
import NativeChurchPatterns as Pattern
import NativeChurchTree as Tree
import NativeChurchLiteralEquality as Church
import NativeChurchLiteralSetoid as Setoid
import NativeChurchProofConversion as Conversion
import NativeTyping as N
private variable m n : Nat

realized : (Γ : N.Context m) (r q : Nat) {t u : P.Code n} (p : Eq._≈_ t u)
  → N.Typ Γ (Church.program r q p)
      (Setoid.relation r q (Tree.encode r (Data.literal t)) (Tree.encode r (Data.literal u)))
realized Γ r q {t} {u} p = N.conversion (Church.typed Γ r q p)
  (Setoid.relation-sorted r q (Tree.encode-typed Γ r (Data.literal t)) (Tree.encode-typed Γ r (Data.literal u)))
  (N.beta-sym (Conversion.index-beta r q Rules.rules
    (Pattern.literal-beta r (lookup (Data.literal t ∷ Data.literal u ∷ [])) Setoid.equation-pattern)))
