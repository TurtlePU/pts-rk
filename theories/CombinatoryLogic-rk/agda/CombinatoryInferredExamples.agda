{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryInferredExamples where

-- Closed computation regressions compare the full inferred DATA records,
-- including reconstructed type code and rank. They do not establish the
-- remaining all-input canonical metadata or proof-history theorem.
open import PTSPrelude
open import FiniteSyntax using (Fin; fzero)
open import Cubical.Data.Maybe using (just)
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryCanonicalAtoms as Atom
import CombinatoryInferredResult as Infer
private module T = A.Syntax A.CatalogueAtom

private
  Γ : C.Context zero
  Γ ()

  U₀ : T.Code zero
  U₀ = T.universe zero

  arrow : T.Code zero
  arrow = Atom.product Γ zero zero U₀ (T.universe zero)

  identity : T.Code zero
  identity = C.compile-fixed Γ zero U₀ (T.var fzero)

  identity-result : Infer.Inferred zero
  identity-result = Infer.inferred identity arrow 1

  function-identity : T.Code zero
  function-identity = C.compile-fixed Γ 1 arrow (T.var fzero)

  function-identity-type : T.Code zero
  function-identity-type = Atom.product Γ 1 1 arrow (T.rename FiniteSyntax.fsuc arrow)

universe-result-computes : Infer.application Γ identity-result (Infer.universe 7)
  ≡ just (Infer.universe 7)
universe-result-computes = refl

function-result-computes : Infer.application Γ
  (Infer.inferred function-identity function-identity-type 2) identity-result ≡ just identity-result
function-result-computes = refl
