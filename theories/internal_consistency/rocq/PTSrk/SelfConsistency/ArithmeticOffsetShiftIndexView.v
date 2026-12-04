(** Recover variable outputs and their numerical offset witnesses from
    the literal auxiliary clauses and original Natural functionality. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHornCases ArithmeticClauseArguments
  ArithmeticBinaryConstructors ArithmeticWitnessAssignments ArithmeticOffsetShiftProgram ArithmeticOffsetShiftCases ArithmeticArgumentPruning ArithmeticOrderDeductions ArithmeticTreeDeductions ArithmeticNaturalFunctionality ArithmeticIndexOffset ArithmeticOffsetShiftIndexSyntax
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
Module ArithmeticOffsetShiftIndexView.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticOffsetShiftIndexSyntax.ArithmeticOffsetShiftIndexSyntax ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition variable_rule (above:bool):=if above then ArithmeticOffsetShiftProgram.above_rule else ArithmeticOffsetShiftProgram.below_rule.
Definition locals (above:bool):=if above then 5 else 4.
Definition output (above:bool):=if above then Var 4 else Var 2.
Definition value (above:bool) i d:=if above then Add i d else i.
Lemma variable_size above : local_count (body (variable_rule above))=locals above.
Proof. destruct above;reflexivity. Qed.
Definition branch_view G above W R T k d a i u (MR:derives G (model W R (Succ W)))
 (HA:derives G (fact R (Succ W) Natural [a;i])) :
 branch (variable_rule above) G W R (Succ W) T (Succ W)
 (invoke Shift [k;d;unary TVar a;u]) (result W R k d i u).
Proof.
 set (l:=locals above).
 pose proof (push l W G _ MR) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push l W G _ HA) as PN;unfold raise in PN;rewrite fact_rename in PN;cbn [map] in PN.
 unfold branch;rewrite variable_size;fold l;unfold raise;rewrite result_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (variable_rule above) R (Succ W) T (Succ W) Shift
 [Var 0;Var 1;unary TVar (Var 2);unary TVar (output above)] [k;d;unary TVar a;u] 0
 ltac:(destruct above;reflexivity) (here _ _)) as HK;
 pose proof (argument C (variable_rule above) R (Succ W) T (Succ W) Shift
 [Var 0;Var 1;unary TVar (Var 2);unary TVar (output above)] [k;d;unary TVar a;u] 1
 ltac:(destruct above;reflexivity) (here _ _)) as HD;
 pose proof (argument C (variable_rule above) R (Succ W) T (Succ W) Shift
 [Var 0;Var 1;unary TVar (Var 2);unary TVar (output above)] [k;d;unary TVar a;u] 2
 ltac:(destruct above;reflexivity) (here _ _)) as HI;
 pose proof (argument C (variable_rule above) R (Succ W) T (Succ W) Shift
 [Var 0;Var 1;unary TVar (Var 2);unary TVar (output above)] [k;d;unary TVar a;u] 3
 ltac:(destruct above;reflexivity) (here _ _)) as HO;
 pose proof (external_premise C (variable_rule above) R (Succ W) T (Succ W)
 (invoke Shift [k;d;unary TVar a;u]) 0 Natural [Var 2;Var 3]
 ltac:(destruct above;cbn;lia) ltac:(destruct above;reflexivity) (here _ _)) as HN;
 assert (HV:derives C (fact (up l R) (Succ (up l W)) Natural [output above;value above (Var 3) (Var 1)])) by
 (destruct above;[exact (external_premise _ ArithmeticOffsetShiftProgram.above_rule R (Succ W) T (Succ W)
 (invoke Shift [k;d;unary TVar a;u]) 1 Natural [Var 4;Add (Var 3) (Var 1)] ltac:(cbn;lia) eq_refl (here _ _))|
 exact HN]) end.
 rewrite variable_size in HK,HD,HI,HO,HN;fold l in HK,HD,HI,HO,HN;cbn [nth] in HK,HD,HI,HO.
 unfold up in HI;rewrite unary_rename in HI.
 match goal with |-derives ?C _=>assert (EI:derives C (Eq (Var 3) (up l i))) end.
 - eapply ArithmeticNaturalFunctionality.natural_unique;[apply under;exact PM| |apply under;exact PN].
   eapply two_equal;[eapply ArithmeticTreeDeductions.unary_injective;exact HI|apply eq_reflexivity|exact HN].
 - eapply introduce;[apply symmetry;exact HO|exact HV|].
   destruct above;[apply or_right|apply or_left];apply and_intro.
   + eapply right_equality;[exact EI|].
     eapply left_equality;[exact HK|].
     exact (and_left _ _ _ (tests _ ArithmeticOffsetShiftProgram.above_rule R (Succ W) T (Succ W)
       (invoke Shift [k;d;unary TVar a;u]) (here _ _))).
   + apply addition;[exact EI|exact HD].
   + eapply right_equality;[exact HK|].
     eapply left_equality;[apply successor;exact EI|].
     exact (and_left _ _ _ (tests _ ArithmeticOffsetShiftProgram.below_rule R (Succ W) T (Succ W)
       (invoke Shift [k;d;unary TVar a;u]) (here _ _))).
   + exact EI.
Defined.
Definition variable_view G W R T k d a i u (MR:derives G (model W R (Succ W)))
 (MT:derives G (ArithmeticOffsetShiftProgram.model W R (Succ W) T (Succ W)))
 (HA:derives G (fact R (Succ W) Natural [a;i]))
 (HF:derives G (fact T (Succ W) Shift [k;d;unary TVar a;u])) : derives G (result W R k d i u).
Proof.
 eapply run;[|exact (ArithmeticOffsetShiftCases.leaf_invert G true W R (Succ W) T (Succ W) k d a u MT HF)].
 split;[exact (branch_view G false W R T k d a i u MR HA)|].
 split;[exact (branch_view G true W R T k d a i u MR HA)|exact tt].
Defined.
End ArithmeticOffsetShiftIndexView.
Print Assumptions ArithmeticOffsetShiftIndexView.variable_view.
