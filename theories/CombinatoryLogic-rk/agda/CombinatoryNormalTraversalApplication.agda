{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryNormalTraversalApplication where

-- The genuine application case of the structural outer traversal. Its
-- hypotheses are the four recursively normalized children and the original
-- annotation typing guards. All new typing follows forward preservation.
open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
import CombinatoryAnnotatedCode as A
import CombinatoryAnnotatedBracket as C
import CombinatoryNormalAlgebra as N
import CombinatoryNormalValues as V
import CombinatoryNormalDeclarations as D
import CombinatoryNormalFamilyOpening as Opening
import CombinatoryCanonicalOperations as Pure
import CombinatoryInferredResult as Infer
import CombinatoryNormalSourceLaws as Source
import CombinatorySourceEquality as Eq
import CombinatoryRawBracket as Erase
import DependentBracketImages as I
import NativeTyping as Native
import NativePreservation as Preservation
import NativeConfluence as Confluence
import DependentCombinatoryReadback as Read
import BoundedReduction as Raw
private module T = A.Syntax A.CatalogueAtom
private variable n : Nat

apply-data : C.Context n → (a b : Nat) → T.Code n → T.Code n → T.Code n → T.Code n → Infer.Inferred n
apply-data Δ a b D E f x = Infer.inferred (Pure.apply Δ a b D B f x) (Pure.instantiate Δ a B x) b
  where B = Opening.code Δ a b D E

module Application {n a b : Nat} {Γ : Native.Context n} {Δ : C.Context n}
  (wf : Native.WellFormed Γ) (d e f x : Native.Term n)
  (nd ne nf nx : V.Value Γ Δ)
  (pd : Raw.Steps d (N.read-term (V.Value.term nd)))
  (pe : Raw.Steps e (N.read-term (V.Value.term ne)))
  (pf : Raw.Steps f (N.read-term (V.Value.term nf)))
  (px : Raw.Steps x (N.read-term (V.Value.term nx)))
  (hd : Native.Typ Γ d (Raw.U a))
  (he : Native.Typ Γ e (Raw.pi d (Raw.U b)))
  (hf : Native.Typ Γ f (Raw.pi d (Raw.app (Raw.shift e) (Raw.var fzero))))
  (hx : Native.Typ Γ x d) where
  domain = D.as-type nd a (Preservation.subject-reductions wf hd pd)
  family-type = N.product domain (N.universe b)
  family = D.at-type ne family-type
    (Native.conversion (Preservation.subject-reductions wf he pe)
      (N.TypeEvidence.sorted (N.Type.evidence family-type))
      (Confluence.steps-beta (Raw.steps-pi pd Raw.done)))
  module Opened = Opening.Open wf domain b family
  body = Opened.type
  classifier = N.product domain body
  abstract
    classifier-forward : Raw.Steps (Raw.pi d (Raw.app (Raw.shift e) (Raw.var fzero))) (N.read-type classifier)
    classifier-forward = Raw.steps-pi pd
      (Raw.steps-trans (Raw.steps-app (Read.rename-steps fsuc pe) Raw.done) Opened.forward)
  function = D.at-type nf classifier
    (Native.conversion (Preservation.subject-reductions wf hf pf)
      (N.TypeEvidence.sorted (N.Type.evidence classifier)) (Confluence.steps-beta classifier-forward))
  argument = D.at-type nx domain
    (Native.conversion (Preservation.subject-reductions wf hx px)
      (N.TypeEvidence.sorted (N.Type.evidence domain)) (Confluence.steps-beta pd))
  type = N.instantiate wf domain body argument
  term : N.Term type
  term = N.application wf domain body function argument
  value : V.Value Γ Δ
  value = V.value b type term
  abstract
    forward : Raw.Steps (Raw.app f x) (N.read-term term)
    forward = Raw.steps-trans (Raw.steps-app pf px) (N.Application.forwards wf domain body function argument)

  data-exact : Infer.inferred (V.code value) (V.classifier value) (V.Value.rank value)
    ≡ apply-data Δ a b (V.code nd) (V.code ne) (V.code nf) (V.code nx)
  data-exact = refl

  abstract
    source : Eq._≈_ (I._·_ (Erase.erase (V.code nf)) (Erase.erase (V.code nx))) (Erase.erase (V.code value))
    source = Source.application wf domain body function argument
