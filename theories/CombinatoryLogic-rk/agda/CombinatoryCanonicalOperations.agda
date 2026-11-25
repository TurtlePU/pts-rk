{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryCanonicalOperations where

-- The independent executable part of the intrinsic normal constructor API.
-- No native term, typing derivation, context validity or canonical witness
-- enters these computations. The fallbacks are excluded by typed totality.
open import PTSPrelude
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryAnnotatedOpening as O
import CombinatoryPrefixReannotation as P
import CombinatoryMetadataHereditary as M
import CombinatoryHereditary as H
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

instantiate : C.Context n → Nat → T.Code (suc n) → T.Code n → T.Code n
instantiate Δ a B x = P.extract (T.universe zero) (M.hereditary a Δ (O.single x) B)

apply : C.Context n → (a b : Nat) → T.Code n → T.Code (suc n) → T.Code n → T.Code n → T.Code n
apply Δ a b D B f x = P.extract (T.application a b D (C.compile-fixed Δ a D B) f x)
  (H.apply (M.hereditary a) Δ a b D (C.compile-fixed Δ a D B) f x)
