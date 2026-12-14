{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryFamilyOpening where

-- Uniform fresh opening of a normal universe-valued family. A fixed image
-- exposes its already-normal body; a neutral family takes one fresh argument.
-- No recursive normalization, native term or witness enters computation.
-- Rebuilding a family this way is a metadata convention, not an eta equation
-- for source terms.
open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
open import Cubical.Data.Maybe using (Maybe; just)
import Cubical.Data.Maybe as Maybe
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalAtoms as Atom
import CombinatoryPrefixReannotation as P
import CombinatoryHereditary as H
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

neutral-body : C.Context n → (a b : Nat) → T.Code n → T.Code n → T.Code (suc n)
neutral-body Γ a b D E = T.application a zero (T.rename fsuc D)
  (C.compile-fixed (Atom.extend Γ a D) a (T.rename fsuc D) (T.universe b))
  (T.rename fsuc E) (T.var fzero)

open-family : C.Context n → (a b : Nat) → T.Code n → T.Code n → Maybe (T.Code (suc n))
open-family Γ a b D E = Maybe.rec (just (neutral-body Γ a b D E))
  (λ view → just (H.Function.body view)) (H.function-view E)

rebuild-family : C.Context n → (a b : Nat) → T.Code n → T.Code n → Maybe (T.Code n)
rebuild-family Γ a b D E = P.choose (open-family Γ a b D E) (λ body → just (C.compile-fixed Γ a D body))
