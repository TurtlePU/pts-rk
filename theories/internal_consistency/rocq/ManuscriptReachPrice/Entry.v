(** Instantiate the bounded request test and initialize it from the two
    physical typing rows in affordable source tables. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFusedSymbolicVectorClock ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingViews GradeInduction.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptDeletionWalk Require Child.
From ManuscriptOperandWeakening Require Install Conversion.
From ManuscriptReachPrice Require Guard.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G x y := (derives G (Le x y)).
Definition at_request (p x w : env) := Guard.state (p 30) (w 2) (x 0) w.
Definition formula := at_request (fun i => Var (23+i)) (fun i => Var (16+i)) Var.
Lemma small : bounded formula.
Proof. apply Guard.bounded_state. Qed.
Lemma literal p x w : ArithmeticFusedSymbolicVectorClock.value 16 formula
 (ArithmeticFusedSymbolicVectorClock.assignment 7 p x) w = at_request p x w.
Proof. unfold ArithmeticFusedSymbolicVectorClock.value, formula, at_request;
 rewrite Guard.state_sub; reflexivity. Qed.
Lemma stable p x w d h : at_request p x (Child.priced w d h) = at_request p x w.
Proof. reflexivity. Qed.

Theorem from_rows G (p x w : env) V H
 (source : derives G (TypingInduction.judgment p x))
 (operand : derives G (typed V H (w 1) (w 3) (w 4) (w 9) (w 5) (w 7) (w 8)))
 (old : le G (p 0) (p 30)) (donor : le G V (p 30))
 (cut : derives G (Eq (w 2) Zero)) : derives G (at_request p x w).
Proof.
 pose (zero_cut := fun i => match i with 2 => Zero | _ => w i end).
 assert (start : derives G (Guard.state (p 30) (zero_cut 2) (x 0) zero_cut)).
 { apply Guard.root.
   - exact (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 3 source) old).
   - eapply transitive; [exact (Workspace.field _ _ _ _ _ 4 operand)|].
     exact (transitive _ _ _ _ donor (ArithmeticTermTowerBounds.increasing 2 G (p 30))).
   - pose (cap := transitive _ _ _ _ donor (ArithmeticTermTowerBounds.increasing 108 G (p 30))).
     unfold Guard.carried; repeat match goal with
     | |- Install.fit _ _ (_ :: _) => apply Conversion.cons_fit
     | |- Install.fit _ _ [] => exact (Conversion.nil_fit _ _)
     end.
     all: eapply transitive; [|exact cap].
     all: first [exact (Workspace.field _ _ _ _ _ 1 operand)|exact (Workspace.field _ _ _ _ _ 2 operand)|
       exact (Workspace.field _ _ _ _ _ 3 operand)|exact (Workspace.field _ _ _ _ _ 5 operand)|
       exact (Workspace.field _ _ _ _ _ 6 operand)].
 }
 apply (Guard.same_child _ _ _ _ _ _ start (reflexive _ _)).
 intros i hit; unfold Guard.kept in hit; cbn [In] in hit.
 destruct i as [|[|[|i]]]; try (apply eq_reflexivity); apply symmetry,cut.
Qed.
Print Assumptions literal.
Print Assumptions from_rows.
