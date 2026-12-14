(** Insertion under a binder uses one fixed insertion table. Numerical
    bounds are explicit and can be obtained from the accepted body clauses. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors
  ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticEnvironmentInsertionProgram ArithmeticEnvironmentInsertionConstructors
  ArithmeticInsertionShiftSyntax ArithmeticEnvironmentInsertionShift.
Module ArithmeticEnvironmentInsertionLift.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
  ArithmeticHereditaryFacts.ArithmeticHereditaryFacts ArithmeticInsertionShiftSyntax.ArithmeticInsertionShiftSyntax.
Definition at_zero G W Y J E v
  (MJ:derives G (ArithmeticEnvironmentInsertionProgram.model Y J (Succ Y)))
  (HC:derives G (Le (limit W) Y)) (HF:derives G (Le (binary GExtend E v) W)) :
  derives G (inserted J (Succ Y) Zero E (binary GExtend E v)).
Proof.
  eapply ArithmeticEnvironmentInsertionConstructors.base;[exact MJ|].
  eapply head_bound;[apply zero|eapply transitive;[apply forget_successor,first_bound|exact HF]|exact HF|exact HC].
Defined.
Definition shifted_lift G B W R T V I Y J k E F X Z v
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (MT:derives G (model W R (Succ B) T (Succ W)))
  (MI:derives G (ArithmeticEnvironmentInsertionProgram.model V I (Succ V)))
  (MJ:derives G (ArithmeticEnvironmentInsertionProgram.model Y J (Succ Y)))
  (HC:derives G (Le (limit W) Y)) (BK:derives G (Le (Succ k) W))
  (BX:derives G (Le (binary GExtend X v) W)) (BZ:derives G (Le (binary GExtend Z v) W))
  (HI:derives G (inserted I (Succ V) k E F))
  (HX:derives G (shift T (Succ W) E X)) (HZ:derives G (shift T (Succ W) F Z)) :
  derives G (inserted J (Succ Y) (Succ k) (binary GExtend X v) (binary GExtend Z v)).
Proof.
  eapply ArithmeticEnvironmentInsertionConstructors.step;[exact MJ| |].
  - exact (ArithmeticEnvironmentInsertionShift.shift_transport G B W R T V I Y J E k F X Z
      MR MT MI MJ HC (forget_successor _ _ _ BK) HI HX HZ).
  - exact (head_bound G W Y (Succ k) (binary GExtend X v) (binary GExtend Z v) BK BX BZ HC).
Defined.
Definition same_table G B W R T Y J k E F X Z v
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (MT:derives G (model W R (Succ B) T (Succ W)))
  (MJ:derives G (ArithmeticEnvironmentInsertionProgram.model Y J (Succ Y)))
  (HC:derives G (Le (limit W) Y)) (BK:derives G (Le (Succ k) W))
  (BX:derives G (Le (binary GExtend X v) W)) (BZ:derives G (Le (binary GExtend Z v) W))
  (HI:derives G (inserted J (Succ Y) k E F))
  (HX:derives G (shift T (Succ W) E X)) (HZ:derives G (shift T (Succ W) F Z)) :
  derives G (inserted J (Succ Y) (Succ k) (binary GExtend X v) (binary GExtend Z v)).
Proof. exact (shifted_lift G B W R T Y J Y J k E F X Z v MR MT MJ MJ HC BK BX BZ HI HX HZ). Defined.
End ArithmeticEnvironmentInsertionLift.
Print Assumptions ArithmeticEnvironmentInsertionLift.at_zero.
Print Assumptions ArithmeticEnvironmentInsertionLift.same_table.
