{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchTreeBound where

-- Quoted finite data are normal, including all lambda annotations. Therefore
-- a FIXED original typed evaluator has one whole-redex budget for all data.
-- The budget is derived from its entire annotated program, not outer rank alone.
open import PTSPrelude
open import FiniteSyntax using (fzero; fsuc)
open import Cubical.Data.Nat using (_+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Nat.Order using (_≤_)
import CombinatoryDataTree as Data
import NativeChurchTree as Tree
import NativeTyping as N
import NativeRanks as Ranks
import NativeSafety as Safety
import NativeRankCoverage as Coverage
import NativeNormalization as Normalize
import BoundedReduction as Raw
import FiniteBounds as Bounds
import RawNormalizationCost as Cost

body-normal : ∀ {n} (t : Data.Tree)
  → Raw.Normal (Tree.body {suc (suc n)} t (Raw.var (fsuc fzero)) (Raw.var fzero))
body-normal Data.leaf = tt
body-normal (Data.node l r) = (tt , body-normal l , tt) , body-normal r , tt

encode-normal : ∀ {n} (r : Nat) (t : Data.Tree) → Raw.Normal (Tree.encode {n} r t)
encode-normal r t = tt , tt , (tt , tt , tt) , body-normal t

weight : Data.Tree → Nat
weight Data.leaf = 1
weight (Data.node l r) = 3 + weight l + weight r

body-nodes : ∀ {n} (t : Data.Tree)
  → Raw.nodes (Tree.body {suc (suc n)} t (Raw.var (fsuc fzero)) (Raw.var fzero)) ≡ weight t
body-nodes Data.leaf = refl
body-nodes (Data.node l r) = cong₂ (λ x y → 3 + x + y) (body-nodes l) (body-nodes r)

encode-nodes : ∀ {n} (r : Nat) (t : Data.Tree) → Raw.nodes (Tree.encode {n} r t) ≡ 10 + weight t
encode-nodes r t = cong (10 +_) (body-nodes t)

application-bound : ∀ {n Γ} {f y : N.Term n} {d r}
  → N.WellFormed Γ → N.RedexBound Γ f d → Ranks.TypeRank Γ f r → Raw.Normal y
  → N.RedexBound Γ (Raw.app f y) (max d r)
application-bound {f = f} {y} {d} {r} wf bound ranked normal = Safety.safe-to-bound
  (Safety.safe-monotone f (Safety.bound-to-safe f wf (fst (snd ranked)) bound) (Ranks.max-left d r) ,
    Safety.normal-rank-safe y (max d r) normal ,
    λ head s hs → subst (λ q → q ≤ max d r) (sym (Ranks.type-rank-unique wf hs ranked)) (Ranks.max-right d r))

module Evaluator {n : Nat} (Γ : N.Context n) (wf : N.WellFormed Γ) (r : Nat)
  (program : N.Term n) (result-family : N.Term (suc n))
  (typed : N.Typ Γ program (Raw.pi (Tree.code-type r) result-family)) where
  private
    whole-program = Coverage.rank-coverage wf typed
    classifier = Ranks.typing-type-rank wf typed

  budget : Nat
  budget = max (fst whole-program) (fst classifier)

  bounded : (t : Data.Tree) → N.RedexBound Γ (Raw.app program (Tree.encode r t)) budget
  bounded t = application-bound wf (snd whole-program) (snd classifier) (encode-normal r t)

  application-typed : (t : Data.Tree)
    → N.Typ Γ (Raw.app program (Tree.encode r t)) (Raw.substitute result-family (Tree.encode r t))
  application-typed t = N.application typed (Tree.encode-typed Γ r t)

  result : (t : Data.Tree) → Normalize.Normalized Γ (Raw.app program (Tree.encode r t))
    (Raw.substitute result-family (Tree.encode r t)) budget
  result t = Normalize.normalize budget wf (application-typed t) (bounded t)

  computes : (t : Data.Tree)
    → Normalize.nf (result t) ≡ Raw.rounds budget (Raw.app program (Tree.encode r t))
  computes t = refl

  input-nodes : (t : Data.Tree)
    → Raw.nodes (Raw.app program (Tree.encode r t)) ≡ suc (Raw.nodes program + (10 + weight t))
  input-nodes t = cong (λ k → suc (Raw.nodes program + k)) (encode-nodes r t)

  output-size : (t : Data.Tree)
    → Raw.nodes (Normalize.nf (result t)) ≤ Bounds.tower budget (suc (Raw.nodes program + (10 + weight t)))
  output-size t = subst (λ k → Raw.nodes (Normalize.nf (result t)) ≤ Bounds.tower budget k)
    (input-nodes t) (Normalize.nf-size (result t))

  -- The bound covers actual rename/substitution/lift and greedy-loop work,
  -- not just the size of the normal form or intermediate reduction states.
  evaluation-work : Data.Tree → Nat
  evaluation-work t = Cost.rounds-work budget (Raw.app program (Tree.encode r t))

  work-bound : (t : Data.Tree)
    → evaluation-work t ≤ Cost.rounds-budget budget (suc (Raw.nodes program + (10 + weight t)))
  work-bound t = subst (evaluation-work t ≤_) (cong (Cost.rounds-budget budget) (input-nodes t))
    (Cost.rounds-bound budget (Raw.app program (Tree.encode r t)))
