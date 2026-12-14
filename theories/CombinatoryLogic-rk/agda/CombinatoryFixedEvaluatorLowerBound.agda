{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryFixedEvaluatorLowerBound where

-- PRECISE EXTERNAL BOUNDARY. No machine hardness theorem or simulation is
-- postulated. Callers supply these ordinary parameters, and the checked
-- theorem composes them with the actual pipeline and its proved work bound.
-- Nguyen, LMCS 20(3:21), 2024, Theorem 7 and Sections 1.1/1.3 supply the
-- mathematical hardness/time-hierarchy argument for the closed Pure Boolean
-- language. The fixed word-operation interpreter's machine simulation is a
-- separate requirement. Neither premise mentions a typed native evaluator's
-- faithfulness, normalization, or the desired nonrepresentation result.
open import PTSPrelude
open import Cubical.Data.Nat using (_+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool.Base using (Bool; true)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Empty using (⊥)
import SKSourceEquality as View
import CombinatoryFixedEvaluator as F
import CombinatoryNormalRepresentationObstruction as Representation
import ElementaryBounds as E
import CombinatoryFixedEvaluatorElementary as Budget

record MachineModel : Set₁ where
  field
    Machine : Set
    run : Machine → View.View zero → Bool
    time : Machine → View.View zero → Nat

module External (model : MachineModel) where
  private module M = MachineModel model

  Correct : M.Machine → Set
  Correct machine = (p : F.Problem)
    → (M.run machine (View.forget (F.term p)) ≡ true → F.accepts p)
      × (F.accepts p → M.run machine (View.forget (F.term p)) ≡ true)

  -- This is the independent machine-language lower bound. It only excludes
  -- elementary-time decisions of the explicit closed simply typed language.
  LowerBound : Set
  LowerBound = (machine : M.Machine) (bound : E.Expr)
    → ((p : F.Problem) → M.time machine (View.forget (F.term p)) ≤ E.eval bound (F.input-size p))
    → Correct machine → ⊥

  record Pipeline : Set where
    field
      decide : View.View zero → Bool
      work : View.View zero → Nat
      budget : Nat → Nat
      bounded : (p : F.Problem) → work (View.forget (F.term p)) ≤ budget (F.input-size p)

  from-program : F.Program → Pipeline
  from-program program = record
    { decide = F.Run.decide program
    ; work = F.Run.work program
    ; budget = F.Run.work-budget program
    ; bounded = F.Run.work-bound program
    }

  -- The simulation implements the literal raw-view pipeline, even on
  -- malformed inputs; source correctness is proved separately. The overhead
  -- covers the actual machine implementation of word/index operations.
  record Simulation (pipeline : Pipeline) : Set where
    private module P = Pipeline pipeline
    field
      machine : M.Machine
      overhead : E.Expr
      run-agrees : (t : View.View zero) → M.run machine t ≡ P.decide t
      time-bound : (p : F.Problem)
        → M.time machine (View.forget (F.term p))
          ≤ E.eval overhead (F.input-size p + P.work (View.forget (F.term p)))

  -- Keeping the ordinary cost/correctness argument generic prevents proof
  -- checking from unfolding a particular compiler or normalizer witness.
  transfer : LowerBound → (pipeline : Pipeline) → Simulation pipeline
    → E.Elementary (Pipeline.budget pipeline)
    → ((p : F.Problem) → (Pipeline.decide pipeline (View.forget (F.term p)) ≡ true → F.accepts p)
        × (F.accepts p → Pipeline.decide pipeline (View.forget (F.term p)) ≡ true)) → ⊥
  transfer lower pipeline simulation (bound , bound-agrees) correct =
    lower S.machine machine-bound machine-bounded machine-correct
    where
    module P = Pipeline pipeline
    module S = Simulation simulation
    machine-bound = E.compose S.overhead (E.add E.argument bound)
    machine-bounded : (p : F.Problem)
      → M.time S.machine (View.forget (F.term p)) ≤ E.eval machine-bound (F.input-size p)
    machine-bounded p = subst (M.time S.machine (View.forget (F.term p)) ≤_) (sym equation)
      (≤-trans (S.time-bound p) (E.monotone S.overhead
        (≤-k+ {m = P.work (View.forget (F.term p))} {n = P.budget (F.input-size p)}
          {k = F.input-size p} (P.bounded p))))
      where
      equation : E.eval machine-bound (F.input-size p)
        ≡ E.eval S.overhead (F.input-size p + P.budget (F.input-size p))
      equation = E.compose-eval S.overhead (E.add E.argument bound) (F.input-size p)
        ∙ cong (λ k → E.eval S.overhead (F.input-size p + k)) (bound-agrees (F.input-size p))
    machine-correct : Correct S.machine
    machine-correct p =
      (λ accepted → fst (correct p) (sym (S.run-agrees _) ∙ accepted)) ,
      (λ e → S.run-agrees _ ∙ snd (correct p) e)

  no-faithful : LowerBound → (program : F.Program) → Simulation (from-program program)
    → F.Run.Faithful program → ⊥
  no-faithful lower program simulation faithful =
    transfer lower (from-program program) simulation (Budget.Bound.elementary program)
      (F.Run.correct program faithful)

  no-normal-representation : LowerBound → (program : F.Program) → Simulation (from-program program)
    → (output-rank : Nat)
    → Representation.Candidate.Implements program output-rank → ⊥
  no-normal-representation lower program simulation output-rank computes =
    no-faithful lower program simulation
      (Representation.Candidate.faithful program output-rank computes)
