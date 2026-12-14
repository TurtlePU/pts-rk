(** The original and displaced de Bruijn numerals of a shifted variable.
    Every index newly inserted by the offset is absent from its image. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHornCases ArithmeticClauseArguments
  ArithmeticBinaryConstructors ArithmeticWitnessAssignments ArithmeticOffsetShiftProgram ArithmeticOffsetShiftCases ArithmeticArgumentPruning ArithmeticOrderDeductions ArithmeticTreeDeductions ArithmeticNaturalFunctionality ArithmeticIndexOffset ArithmeticOffsetShiftIndexSyntax
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticSourceModelWitnesses ArithmeticOffsetShiftIndexView ArithmeticAdditionOrder.
Module ArithmeticOffsetVariableProvenance.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticOffsetShiftIndexSyntax.ArithmeticOffsetShiftIndexSyntax ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticOffsetShiftIndexView.ArithmeticOffsetShiftIndexView.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rn:=rename_term.
Definition callback G R W k d a u X:=forall K f (above:bool) i c,ext G K f->
 derives K (fact (rn f R) (Succ(rn f W)) Natural [rn f a;i])->
 derives K (if above then Le (rn f k) i else Le (Succ i) (rn f k))->
 derives K (Eq (rn f u) (unary TVar c))->
 derives K (fact (rn f R) (Succ(rn f W)) Natural [c;value above i (rn f d)])->derives K (rename_formula f X).
Definition branch_witness G above W R T k d a u X (go:callback G R W k d a u X):
 branch (variable_rule above) G W R (Succ W) T (Succ W) (invoke Shift [k;d;unary TVar a;u]) X.
Proof.
 set (l:=locals above);unfold branch;rewrite variable_size;fold l;unfold raise.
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

 eapply (go _ (fun i=>l+i) above (Var 3) (output above));[apply ArithmeticSourceModelWitnesses.under_block| | |apply symmetry;exact HO|].
 - eapply two_equal;[eapply ArithmeticTreeDeductions.unary_injective;exact HI|apply eq_reflexivity|exact HN].
 - destruct above.
   + eapply left_equality;[exact HK|];exact (and_left _ _ _ (tests _ ArithmeticOffsetShiftProgram.above_rule R (Succ W) T (Succ W) (invoke Shift [k;d;unary TVar a;u]) (here _ _))).
   + eapply right_equality;[exact HK|];exact (and_left _ _ _ (tests _ ArithmeticOffsetShiftProgram.below_rule R (Succ W) T (Succ W) (invoke Shift [k;d;unary TVar a;u]) (here _ _))).
 - destruct above;[eapply two_equal;[apply eq_reflexivity|apply addition;[apply eq_reflexivity|exact HD]|exact HV]|exact HV].
Defined.
Theorem observe G W R T k d a u X (M:derives G (ArithmeticOffsetShiftProgram.model W R (Succ W) T (Succ W)))
 (F:derives G (ArithmeticOffsetShiftProgram.fact T (Succ W) k d (unary TVar a) u)) (go:callback G R W k d a u X):derives G X.
Proof. eapply run;[|exact (ArithmeticOffsetShiftCases.leaf_invert G true W R (Succ W) T (Succ W) k d a u M F)];split;[exact (branch_witness G false W R T k d a u X go)|split;[exact (branch_witness G true W R T k d a u X go)|exact tt]]. Qed.
Theorem gap G W R T k d j a u X (M:derives G (ArithmeticOffsetShiftProgram.model W R (Succ W) T (Succ W)))
 (F:derives G (ArithmeticOffsetShiftProgram.fact T (Succ W) k d (unary TVar a) u))
 (lo:derives G (Le k j)) (hi:derives G (Le (Succ j) (Add k d)))
 (go:forall K f (above:bool) v c,ext G K f->derives K (if above then Le (Succ(rn f j)) v else Le (Succ v) (rn f j))->
 derives K (Eq (rn f u) (unary TVar c))->derives K (fact (rn f R) (Succ(rn f W)) Natural [c;v])->derives K (rename_formula f X)):derives G X.
Proof.
 eapply (observe G W R T k d a u X M F);intros K f above i c mv N C E V;eapply (go K f above (value above i (rn f d)) c mv);[|exact E|exact V].
 destruct above;[eapply transitive;[exact (mv _ hi)|apply ArithmeticAdditionOrder.left_monotone;exact C]|eapply transitive;[exact C|exact (mv _ lo)]].
Qed.
End ArithmeticOffsetVariableProvenance.
Print Assumptions ArithmeticOffsetVariableProvenance.gap.
