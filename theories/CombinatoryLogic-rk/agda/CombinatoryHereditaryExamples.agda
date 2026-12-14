{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryHereditaryExamples where

-- Computation tests exercise an actual function-valued substitution, including
-- one nested below another canonical function. These are finite examples, not
-- a proof of the all-typed normalization/whole-record canonicity obligations.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero; fsuc)
open import Cubical.Data.Maybe using (just)
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalAtoms as Atoms
import CombinatoryAnnotatedOpening as O
import CombinatoryHereditary as H
private module T = A.Syntax A.CatalogueAtom

private
  Γ : C.Context 1
  Γ i = zero , T.universe zero

  id₀ : T.Code 1
  id₀ = C.compile-fixed Γ zero (T.universe zero) (T.var fzero)

  arrow : T.Code 1
  arrow = Atoms.product Γ zero zero (T.universe zero) (T.universe zero)

  Γf : C.Context 2
  Γf = Atoms.extend Γ 1 arrow

  function-use : T.Code 2
  function-use = T.application zero zero (T.universe zero)
    (C.compile-fixed Γf zero (T.universe zero) (T.universe zero))
    (T.var fzero) (T.var (fsuc fzero))

-- A newly created redex is evaluated by the strict rank descent.
function-valued : H.hereditary 1 Γ (O.single id₀) function-use ≡ just (T.var fzero)
function-valued = refl

-- The zero budget really refuses the same redex; the accepted example is not
-- merely the syntactic substitution branch in disguise.
open import Cubical.Data.Maybe using (nothing)
rank-exhausted : H.hereditary zero Γ (O.single id₀) function-use ≡ nothing
rank-exhausted = refl

private
  use-under : T.Code 3
  use-under = T.application zero zero (T.universe zero)
    (C.compile-fixed (Atoms.extend Γf zero (T.universe zero)) zero (T.universe zero) (T.universe zero))
    (T.var (fsuc fzero)) (T.var fzero)

  suspended : T.Code 2
  suspended = C.compile-fixed Γf zero (T.universe zero) use-under

  expected : T.Code 1
  expected = C.compile-fixed Γ zero (T.universe zero) (T.var fzero)

under-function : H.hereditary 1 Γ (O.single id₀) suspended ≡ just expected
under-function = refl
