{-# OPTIONS --cubical --safe --guardedness #-}
module CombinatoryFixedEvaluator where

-- Concrete fixed-program obstruction transfer, before the EXTERNAL machine
-- lower bound. The executable decision procedure uses only the proof-free
-- Church input encoder, the original greedy evaluator, and structural output
-- comparison. Its correctness requires faithful output conversion; its work
-- bound does not. No original typing of compiled input expansions is assumed.
open import PTSPrelude
open import Cubical.Data.Nat using (_+_; _·_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool.Base using (Bool; true)
open import Cubical.Data.Sigma.Base using (_×_)
open import BinderFreeCore using (Ty; ι; _⇒_)
import SKSource as L
import SKSourceEquality as View
import CombinatoryChurchEncoding as C
import CombinatoryChurchEncodingSound as Sound
import CombinatoryChurchSurface as Surface
import CombinatoryChurchQuotationCost as Quote
import CombinatoryDataTree as Data
import NativeChurchTree as Tree
import NativeChurchTreeBound as TreeBound
import NativeTyping as N
import NativeNormalization as Normal
import NativeResultComparison as Compare
import BoundedReduction as R
import RawSizeBounds as Size
import RawNormalizationCost as Cost
import FiniteBounds as Bound

Boolean : Ty
Boolean = ι ⇒ (ι ⇒ ι)
truth : L.Source L.ε Boolean
truth = L.lam (L.lam (L.var (L.vs L.vz)))
truth-pure : C.Pure truth
truth-pure = C.pure-lam (C.pure-lam (C.pure-var (L.vs L.vz)))

record Problem : Set where
  constructor problem
  field
    term : L.Source L.ε Boolean
    pure : C.Pure term
open Problem public

input-size : Problem → Nat
input-size p = R.nodes (Sound.erase (term p))
accepts : Problem → Set
accepts p = N.Beta (Sound.close (term p)) (Sound.close truth)

-- A single fixed CLOSED original program. Its result type may depend on the
-- input; no uniform outer rank or redex bound is supplied by the caller.
record Program : Set where
  field
    rank : Nat
    code : N.Term zero
    result-family : N.Term 1
    typed : N.Typ N.empty code (R.pi (Tree.code-type rank) result-family)

module Run (program : Program) where
  private module P = Program program
  module E = TreeBound.Evaluator N.empty N.wf-empty P.rank P.code P.result-family P.typed

  input : View.View zero → N.Term zero
  input t = R.app P.code (Quote.encode P.rank t)
  output : View.View zero → N.Term zero
  output t = R.rounds E.budget (input t)
  normalized : (t : View.View zero)
    → Normal.Normalized N.empty (input t)
      (R.substitute P.result-family (Quote.encode P.rank t)) E.budget
  normalized t = E.result (Data.annotated (Surface.close t))

  reference : N.Term zero
  reference = output (View.forget truth)
  decide : View.View zero → Bool
  decide t = Compare.equal (output t) reference

  -- This is a semantic correctness condition for the CANDIDATE evaluator,
  -- not a termination/complexity assumption and not an assumed obstruction.
  -- Every faithful canonical normal-form representation supplies these laws.
  record Faithful : Set where
    field
      preserve : (t u : Problem)
        → N.Beta (Sound.close (term t)) (Sound.close (term u))
        → N.Beta (input (View.forget (term t))) (input (View.forget (term u)))
      reflect : (t u : Problem)
        → N.Beta (input (View.forget (term t))) (input (View.forget (term u)))
        → N.Beta (Sound.close (term t)) (Sound.close (term u))

  correct : Faithful → (t : Problem)
    → (decide (View.forget (term t)) ≡ true → accepts t)
      × (accepts t → decide (View.forget (term t)) ≡ true)
  correct faithful t =
    (λ accepted → Faithful.reflect faithful t (problem truth truth-pure)
      (Normal.normalization-reflects (normalized (View.forget (term t)))
        (normalized (View.forget truth)) (Compare.equal-sound _ _ accepted))) ,
    (λ e → Compare.equal-complete _ _
      (Normal.normalization-coherent (normalized (View.forget (term t)))
        (normalized (View.forget truth))
        (Faithful.preserve faithful t (problem truth truth-pure) e)))

  -- Counts the fixed reference's construction/evaluation too; precomputing
  -- it is unnecessary for the bound. The single application node is charged.
  reference-work : Nat
  reference-work = 1 + (Quote.construction-work P.rank (View.forget truth) +
    Cost.rounds-work E.budget (input (View.forget truth)))
  work : View.View zero → Nat
  work t = 1 + (Quote.construction-work P.rank t +
    (Cost.rounds-work E.budget (input t) + (reference-work + Compare.work (output t) reference)))

  input-budget : Nat → Nat
  input-budget n = suc (R.nodes P.code + Quote.size-budget n)
  work-budget : Nat → Nat
  work-budget n = 1 + (Quote.construction-budget P.rank n +
    (Cost.rounds-budget E.budget (input-budget n) +
      (reference-work + Bound.tower E.budget (input-budget n))))

  input-bound : (t : Problem)
    → R.nodes (input (View.forget (term t))) ≤ input-budget (input-size t)
  input-bound t = suc-≤-suc (≤-k+ {k = R.nodes P.code} (Quote.encode-size P.rank (pure t)))

  private
    rounds-budget-monotone : (d : Nat) {m n : Nat} → m ≤ n
      → Cost.rounds-budget d m ≤ Cost.rounds-budget d n
    rounds-budget-monotone d p = Bound.product-monotone {a = suc d} {b = suc d}
      ≤-refl (≤-k+ {k = 1} (Cost.step-monotone (Bound.tower-monotone d p)))

  output-bound : (t : Problem)
    → R.nodes (output (View.forget (term t))) ≤ Bound.tower E.budget (input-budget (input-size t))
  output-bound t = ≤-trans (Size.rounds-size E.budget (input (View.forget (term t))))
    (Bound.tower-monotone E.budget (input-bound t))

  work-bound : (t : Problem)
    → work (View.forget (term t)) ≤ work-budget (input-size t)
  work-bound t = suc-≤-suc (≤-+-≤ (Quote.construction-bound P.rank (pure t))
    (≤-+-≤ (≤-trans (Cost.rounds-bound E.budget (input (View.forget (term t))))
      (rounds-budget-monotone E.budget (input-bound t)))
      (≤-k+ {k = reference-work} (≤-trans (Compare.work-bound (output (View.forget (term t))) reference)
        (output-bound t)))))
