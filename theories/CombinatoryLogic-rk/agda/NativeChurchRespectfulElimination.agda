{-# OPTIONS --cubical --safe --guardedness #-}
module NativeChurchRespectfulElimination where

-- Native, indexed quotient-elimination CONTRACT. An ordinary Church algebra
-- consists of an ACTUAL typed motive and ACTUAL typed method programs for the
-- whole finite table, including its equation rows. To interpret an equation,
-- its motive result must compute to the chosen ranked Leibniz equality. That
-- beta specification is a property of the supplied target motive; no proof
-- of the resulting equality or its dependent transport is assumed below.
--
-- This module is distinct from equality of Church functions and from native
-- no-junk. A concrete source/target interpretation must still instantiate
-- its motive, methods and beta specification.
open import PTSPrelude
open import FiniteSyntax using (Fin)
import ChurchRuleSyntax as Rule
import NativeChurchRuleMethods as Method
import NativeChurchRuleFold as Fold
import NativeLeibniz as Equality
import NativeTyping as N
import BoundedReduction as R
private variable n k : Nat

module Table (r q : Nat) (rules : Fin k → Rule.Rule) where
  record Algebra (Γ : N.Context n) : Set where
    field
      motive : N.Term n
      methods : Fin k → N.Term n
      motive-typed : N.Typ Γ motive (Method.predicate r q)
      methods-typed : (i : Fin k) → N.Typ Γ (methods i) (Method.method r (rules i) motive)
  open Algebra

  run : {Γ : N.Context n} → Algebra Γ → N.Term n → N.Term n
  run A p = Fold.fold k p (motive A) (methods A)
  run-typed : {Γ : N.Context n} (A : Algebra Γ) {J p : N.Term n}
    → N.Typ Γ p (Method.proof-type r q rules J)
    → N.Typ Γ (run A p) (R.app (motive A) J)
  run-typed A p = Fold.typed r q rules (methods A) p (motive-typed A) (methods-typed A)

  -- The equality-predicate rank is independent of the data/proof ranks.
  -- Original typing/sorting of the target endpoints remains explicit.
  equation-typed : {Γ : N.Context n} (A : Algebra Γ) {J p X x y : N.Term n} {a : Nat}
    (predicate-rank : Nat)
    → N.Typ Γ p (Method.proof-type r q rules J)
    → N.Typ Γ X (R.U a) → N.Typ Γ x X → N.Typ Γ y X
    → N.Beta (R.app (motive A) J) (Equality.equality predicate-rank X x y)
    → N.Typ Γ (run A p) (Equality.equality predicate-rank X x y)
  equation-typed A predicate-rank hp hX hx hy specification = N.conversion
    (run-typed A hp) (Equality.equality-sorted predicate-rank hX hx hy) specification

  transport-value : {Γ : N.Context n} → Algebra Γ → N.Term n → N.Term n → N.Term n → N.Term n
  transport-value A p F z = Equality.transport-term (run A p) F z
  transport-typed : {Γ : N.Context n} (A : Algebra Γ) {J p X x y F z : N.Term n} {a : Nat}
    (predicate-rank : Nat)
    → N.Typ Γ p (Method.proof-type r q rules J)
    → N.Typ Γ X (R.U a) → N.Typ Γ x X → N.Typ Γ y X
    → N.Beta (R.app (motive A) J) (Equality.equality predicate-rank X x y)
    → N.Typ Γ F (Equality.motive predicate-rank X)
    → N.Typ Γ z (R.app F x)
    → N.Typ Γ (transport-value A p F z) (R.app F y)
  transport-typed A predicate-rank hp hX hx hy specification hF hz =
    Equality.transport-typed predicate-rank
      (equation-typed A predicate-rank hp hX hx hy specification) hF hz
