{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryPrefixRealization where

-- Source correctness of the complete fixed-head prefix reannotator.
-- Its induction follows the actual SNOC argument data, including both
-- recursively generated metadata heads at each shorter prefix.
open import PTSPrelude
open import FiniteSyntax using (Fin)
open import Cubical.Data.Maybe using (just)
open import Cubical.Data.Maybe.Properties using (just-inj)
import StrongCombinatory as C
import CatalogueStages as St
import AnnotatedCombinatorySource as A
import CombinatoryPrefixReannotation as P
import CombinatoryTypedPackages as Q
import CombinatoryPackagePositions as Pos
import CombinatoryArgumentRealization as V
import CombinatoryRealizedSpine as R
import CombinatoryPrefixFrame as Frame
import CombinatoryPrefixInductionStep as Step
import CombinatoryTupleInputs as Inputs
import CombinatoryTupleViews as Views

realize : ∀ {n} (Ω : A.CatalogueSource.Context n) (xs : P.Arguments n)
  (h : P.Head) (package : Q.Package C.empty)
  → Q.at (P.classifier h) (P.length xs) ≡ just package → R.At Ω h xs package
realize Ω P.empty h package p = R.empty-at Ω h package p
realize Ω (P.snoc xs x) h package p = R.move-at Ω package-path clause
  where
  c = P.classifier h
  found = Pos.next c (P.length xs) package p
  j = fst found
  position = fst (snd found)
  count = fst (snd (snd found))
  package-path : Frame.Frame.next-package c j ≡ package
  package-path = just-inj _ _ (sym (Frame.next-at c j)
    ∙ cong (Q.at c) (cong suc count) ∙ p)
  clause = Step.Step.realized Ω h xs x j position count (realize Ω xs)

-- A bounded actual source tuple and independently realized input arguments
-- suffice. No desired output typing or classifier representation is assumed.
realize-prefix : ∀ {n} (Ω : A.CatalogueSource.Context n) (h : P.Head)
  (e : Fin (suc (P.arity (P.classifier h))))
  (σ : C.Sub (A.CatalogueSource.world Ω) (Q.context (Q.partial (P.classifier h) e)))
  (xs : P.Arguments n)
  → V.Tuple Ω (Q.telescope (Q.partial (P.classifier h) e)) σ xs
  → R.Realization Ω h xs (Q.partial (P.classifier h) e) σ
realize-prefix Ω h e σ xs args = realize Ω xs h (Q.partial (P.classifier h) e)
  (cong (Q.at (P.classifier h)) (V.tuple-length (Q.telescope (Q.partial (P.classifier h) e)) σ args) ∙ Pos.indexed-at (P.classifier h) e) σ args

-- The tuple itself can be constructed from independent typed SNOC inputs.
-- Thus the caller need not supply a completed tuple substitution.
realize-inputs : ∀ {n} (Ω : A.CatalogueSource.Context n) (h : P.Head)
  (e : Fin (suc (P.arity (P.classifier h))))
  (xs : Inputs.Inputs.Arguments Ω (Views.view (Q.telescope (Q.partial (P.classifier h) e))))
  → R.Realization Ω h (Inputs.Inputs.codes Ω xs) (Q.partial (P.classifier h) e)
      (Inputs.Inputs.collect Ω xs)
realize-inputs Ω h e xs = realize-prefix Ω h e (Inputs.Inputs.collect Ω xs) (Inputs.Inputs.codes Ω xs)
  (Views.inputs-realize Ω (Q.telescope (Q.partial (P.classifier h) e)) xs)
