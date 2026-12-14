(** Mixed-width instance of the original offset-variable provenance proof.
    The external Natural rows live at V and the offset graph lives at W. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHornCases ArithmeticClauseArguments
  ArithmeticBinaryConstructors ArithmeticWitnessAssignments ArithmeticOffsetShiftProgram ArithmeticOffsetShiftCases ArithmeticArgumentPruning ArithmeticOrderDeductions ArithmeticTreeDeductions ArithmeticNaturalFunctionality ArithmeticIndexOffset ArithmeticOffsetShiftIndexSyntax
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticSourceModelWitnesses ArithmeticOffsetShiftIndexView ArithmeticAdditionOrder.
From PTSrk.SelfConsistency Require Import ArithmeticIndexOffset ArithmeticNaturalFunctionality.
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
Definition branch_witness G above W V R T k d a u X (go:callback G R V k d a u X):
 branch (variable_rule above) G W R (Succ V) T (Succ W) (invoke Shift [k;d;unary TVar a;u]) X.
Proof.
 set (l:=locals above);unfold branch;rewrite variable_size;fold l;unfold raise.
 match goal with |-derives ?C _=>
 pose proof (argument C (variable_rule above) R (Succ V) T (Succ W) Shift
 [Var 0;Var 1;unary TVar (Var 2);unary TVar (output above)] [k;d;unary TVar a;u] 0
 ltac:(destruct above;reflexivity) (here _ _)) as HK;
 pose proof (argument C (variable_rule above) R (Succ V) T (Succ W) Shift
 [Var 0;Var 1;unary TVar (Var 2);unary TVar (output above)] [k;d;unary TVar a;u] 1
 ltac:(destruct above;reflexivity) (here _ _)) as HD;
 pose proof (argument C (variable_rule above) R (Succ V) T (Succ W) Shift
 [Var 0;Var 1;unary TVar (Var 2);unary TVar (output above)] [k;d;unary TVar a;u] 2
 ltac:(destruct above;reflexivity) (here _ _)) as HI;
 pose proof (argument C (variable_rule above) R (Succ V) T (Succ W) Shift
 [Var 0;Var 1;unary TVar (Var 2);unary TVar (output above)] [k;d;unary TVar a;u] 3
 ltac:(destruct above;reflexivity) (here _ _)) as HO;
 pose proof (external_premise C (variable_rule above) R (Succ V) T (Succ W)
 (invoke Shift [k;d;unary TVar a;u]) 0 Natural [Var 2;Var 3]
 ltac:(destruct above;cbn;lia) ltac:(destruct above;reflexivity) (here _ _)) as HN;
 assert (HV:derives C (fact (up l R) (Succ (up l V)) Natural [output above;value above (Var 3) (Var 1)])) by
 (destruct above;[exact (external_premise _ ArithmeticOffsetShiftProgram.above_rule R (Succ V) T (Succ W)
 (invoke Shift [k;d;unary TVar a;u]) 1 Natural [Var 4;Add (Var 3) (Var 1)] ltac:(cbn;lia) eq_refl (here _ _))|
 exact HN]) end.
 rewrite variable_size in HK,HD,HI,HO,HN;fold l in HK,HD,HI,HO,HN;cbn [nth] in HK,HD,HI,HO.
 unfold up in HI;rewrite unary_rename in HI.

 eapply (go _ (fun i=>l+i) above (Var 3) (output above));[apply ArithmeticSourceModelWitnesses.under_block| | |apply symmetry;exact HO|].
 - eapply two_equal;[eapply ArithmeticTreeDeductions.unary_injective;exact HI|apply eq_reflexivity|exact HN].
 - destruct above.
   + eapply left_equality;[exact HK|];exact (and_left _ _ _ (tests _ ArithmeticOffsetShiftProgram.above_rule R (Succ V) T (Succ W) (invoke Shift [k;d;unary TVar a;u]) (here _ _))).
   + eapply right_equality;[exact HK|];exact (and_left _ _ _ (tests _ ArithmeticOffsetShiftProgram.below_rule R (Succ V) T (Succ W) (invoke Shift [k;d;unary TVar a;u]) (here _ _))).
 - destruct above;[eapply two_equal;[apply eq_reflexivity|apply addition;[apply eq_reflexivity|exact HD]|exact HV]|exact HV].
Defined.
Theorem observe G W V R T k d a u X (M:derives G (ArithmeticOffsetShiftProgram.model W R (Succ V) T (Succ W)))
 (F:derives G (ArithmeticOffsetShiftProgram.fact T (Succ W) k d (unary TVar a) u)) (go:callback G R V k d a u X):derives G X.
Proof. eapply run;[|exact (ArithmeticOffsetShiftCases.leaf_invert G true W R (Succ V) T (Succ W) k d a u M F)];split;[exact (branch_witness G false W V R T k d a u X go)|split;[exact (branch_witness G true W V R T k d a u X go)|exact tt]]. Qed.

(** Read the index and its writing directly from the physical offset matrix. *)
Theorem from_rows G W V R T k d a i y Z
 (M:derives G(ArithmeticOffsetShiftProgram.model W R(Succ V)T(Succ W)))
 (raw:derives G(model V R(Succ V)))(N:derives G(fact R(Succ V)Natural[a;i]))
 (F:derives G(ArithmeticOffsetShiftProgram.fact T(Succ W)k d(unary TVar a)y))
 (use:forall J f c j,ext G J f->derives J(ArithmeticIndexOffset.offset(rn f k)(rn f d)(rn f i)j)->
 derives J(Eq(rn f y)(unary TVar c))->derives J(fact(rn f R)(Succ(rn f V))Natural[c;j])->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(observe G W V R T k d a y Z M F);intros J f above j c mv n guard eq num.
 pose proof(mv _ raw)as dst;rewrite model_rename in dst.
 pose proof(mv _ N)as n0;rewrite fact_rename in n0.
 pose(same:=ArithmeticNaturalFunctionality.natural_unique J _ _ _ _ _ dst n n0).
 apply(use J f c(value above j(rn f d))mv);[|exact eq|exact num].
 eapply ArithmeticIndexOffset.input_equal;[exact same|].
 destruct above;[apply or_right|apply or_left];apply and_intro;[exact guard|apply eq_reflexivity|exact guard|apply eq_reflexivity].
Qed.
Print Assumptions from_rows.
