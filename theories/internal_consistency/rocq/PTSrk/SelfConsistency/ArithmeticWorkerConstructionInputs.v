(** All three input modes expose the literal annotated children in the same bounded
    view. Child bounds come from the supplied destination input code. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticWitnessAssignments ArithmeticShiftNodeView ArithmeticHereditaryNaturalitySetup ArithmeticWorkerConstructionMode ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionBounds.
Module ArithmeticWorkerConstructionInputs.
Import ArithmeticWorkerConstructionMode.ArithmeticWorkerConstructionMode.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax.ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionBounds.ArithmeticWorkerConstructionBounds.
Lemma next_successor q k : next q (Succ k)=Succ (next q k).
Proof. destruct q;reflexivity. Qed.
Definition point mode P q k a b s c d:=And (Eq s (binary (tag q) c d))
 (And (input mode P k a c) (input mode P (next q k) b d)).
Definition result mode P q k a b s:=exists_block 2 (range_bound P)
 (point mode (up_parameters 2 P) q (up 2 k) (up 2 a) (up 2 b) (up 2 s) (Var 1) (Var 0)).
Lemma point_bounded mode P q k a b s c d : bounded (point mode P q k a b s c d).
Proof. apply bounded_and;[constructor|apply bounded_and;apply input_bounded]. Qed.
Lemma result_bounded mode P q k a b s : bounded (result mode P q k a b s).
Proof. apply exists_bounded,point_bounded. Qed.
Lemma point_rename mode P q k a b s c d f : rename_formula f (point mode P q k a b s c d)=point mode (rename_parameters f P) q (rename_term f k) (rename_term f a) (rename_term f b) (rename_term f s) (rename_term f c) (rename_term f d).
Proof. unfold point;cbn [rename_formula];rewrite binary_rename,!input_rename,next_rename;reflexivity. Qed.
Lemma point_subst mode P q k a b s c d f : subst_formula f (point mode P q k a b s c d)=point mode (subst_parameters f P) q (subst_term f k) (subst_term f a) (subst_term f b) (subst_term f s) (subst_term f c) (subst_term f d).
Proof. unfold point;cbn [subst_formula];rewrite !input_subst;destruct q;reflexivity. Qed.
Lemma result_rename mode P q k a b s f : rename_formula f (result mode P q k a b s)=result mode (rename_parameters f P) q (rename_term f k) (rename_term f a) (rename_term f b) (rename_term f s).
Proof. unfold result;rewrite block_rename,point_rename,range_bound_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma result_subst mode P q k a b s f : subst_formula f (result mode P q k a b s)=result mode (subst_parameters f P) q (subst_term f k) (subst_term f a) (subst_term f b) (subst_term f s).
Proof. unfold result;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,range_bound_subst,up_parameters_subst,!lifted_up;cbn [subst_term ArithmeticGroundHornSyntax.lifts lift_subst];reflexivity. Qed.
Definition introduce G mode P q k a b s c d
 (BS:derives G (Le s (range_bound P))) (HE:derives G (Eq s (binary (tag q) c d)))
 (HC:derives G (input mode P k a c)) (HD:derives G (input mode P (next q k) b d)) : derives G (result mode P q k a b s).
Proof.
 pose proof (left_equality G s (binary (tag q) c d) (range_bound P) HE BS) as BT.
 unfold result;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>d|_=>c end)).
 - intros [|[|z]] Hz;try lia;[exact (second_child G P (tag q) c d BT)|exact (first_child G P (tag q) c d BT)].
 - rewrite point_subst,parameters_assign,!assign_up;cbn [subst_term];apply and_intro;[exact HE|apply and_intro;assumption].
Defined.
Lemma next_index q mode k : next q (input_index mode k)=input_index mode (next q k).
Proof. destruct q,mode;reflexivity. Qed.
Lemma aligned_input (offset:bool) P k t s :
 input (if offset then NextCutoff else SameCutoff) P k t s=
 shifted P (input_index (if offset then NextCutoff else SameCutoff) k) t s.
Proof. destruct offset;reflexivity. Qed.
Definition aligned G (offset:bool) P q k a b s (HM:derives G (conditions P))
 (BS:derives G (Le s (range_bound P))) (HI:derives G (input (if offset then NextCutoff else SameCutoff) P k (binary (tag q) a b) s)) : derives G (result (if offset then NextCutoff else SameCutoff) P q k a b s).
Proof.
 pose proof (push 2 (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P)) G _ BS) as PB;unfold raise in PB;cbn [rename_formula] in PB;rewrite range_bound_rename in PB.
 rewrite aligned_input in HI.
 pose proof (ArithmeticShiftNodeView.node_view G q _ _ (input_index (if offset then NextCutoff else SameCutoff) k) a b s (ArithmeticHereditaryNaturalitySetup.completion_model G (transport P) (transport_conditions G P HM)) HI) as HV.
 unfold ArithmeticShiftNodeView.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite result_rename.
 eapply introduce;[apply under;exact PB|eapply and_left;apply here|rewrite aligned_input|rewrite aligned_input].
 - match goal with |-derives (?A::?C) _=>pose proof (and_left _ _ _ (and_right _ _ _ (here C A))) as HC end.
   destruct offset;exact HC.
 - match goal with |-derives (?A::?C) _=>pose proof (and_right _ _ _ (and_right _ _ _ (here C A))) as HD end.
   destruct offset,q;exact HD.
Defined.
Definition view G mode P q k a b s (HM:derives G (conditions P))
 (BS:derives G (Le s (range_bound P))) (HI:derives G (input mode P k (binary (tag q) a b) s)) : derives G (result mode P q k a b s).
Proof. destruct mode.
 - eapply introduce;[exact BS|apply symmetry;exact HI|apply eq_reflexivity|apply eq_reflexivity].
 - exact (aligned G false P q k a b s HM BS HI).
 - exact (aligned G true P q k a b s HM BS HI).
Defined.
End ArithmeticWorkerConstructionInputs.
Print Assumptions ArithmeticWorkerConstructionInputs.view.
