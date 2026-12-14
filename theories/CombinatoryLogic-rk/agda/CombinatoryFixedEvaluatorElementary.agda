{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryFixedEvaluatorElementary where

-- The whole construction/evaluation/observation budget is represented by
-- an explicit finite elementary expression. No elementary-bound premise
-- remains in the final fixed-evaluator obstruction transfer.
open import PTSPrelude
open import ElementaryBounds
import CombinatoryFixedEvaluator as F
import CombinatoryChurchElementary as Church
import NativeNormalizationElementary as Native
import BoundedReduction as Raw

module Bound (program : F.Program) where
  private module P = F.Program program
  private module Run = F.Run program

  input-function : Function
  input-function = change (literal 1 ⊕ (literal (Raw.nodes P.code) ⊕ Church.size-function))
    Run.input-budget (λ _ → refl)

  budget-function : Function
  budget-function = change (literal 1 ⊕ (Church.quotation-function P.rank ⊕
    (Native.rounds Run.E.budget input-function ⊕
      (literal Run.reference-work ⊕ Native.raised Run.E.budget input-function))))
    Run.work-budget (λ _ → refl)

  abstract
    elementary : Elementary Run.work-budget
    elementary = certificate budget-function
