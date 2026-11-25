(** The concrete bounded property used for joint least-relation induction.
    Typing preservation includes its actual well-formed target context. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticContextInsertionBounds ArithmeticContextInsertionSyntax
  ArithmeticInsertionBaseSyntax ArithmeticReadbackScopeBounds ArithmeticReadbackShiftSetup ArithmeticSubstitutionTransportCarrier
  ArithmeticLookupShiftSetup ArithmeticNormalCallBounds.
From PTSrk.SelfConsistency Require Import ArithmeticInductionSyntax ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticTypingShiftSetup.
Module ArithmeticTypingShiftSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticTypingShiftSetup.ArithmeticTypingShiftSetup.
Definition wf_point P n D k E:=
  Imp (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (context_bound P)) n D k E)
    (fact (out_aux P) (Succ (out_aux_bound P)) (slot Wf) [Succ n;E]).
Definition typing_point P n D t A k E u B:=
  Imp (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (context_bound P)) n D k E)
    (Imp (fact (shift_table P) (Succ (shift_bound P)) Shift [k;t;u])
      (Imp (fact (shift_table P) (Succ (shift_bound P)) Shift [k;A;B])
        (And (fact (out_aux P) (Succ (out_aux_bound P)) (slot Wf) [Succ n;E])
          (fact (out_aux P) (Succ (out_aux_bound P)) (slot Typing) [Succ n;E;u;B])))).
Definition wf_result P n D:=alls 2 (context_bound P)
  (wf_point (up_parameters 2 P) (up 2 n) (up 2 D) (Var 1) (Var 0)).
Definition typing_result P n D t A:=alls 4 (context_bound P)
  (typing_point (up_parameters 4 P) (up 4 n) (up 4 D) (up 4 t) (up 4 A) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition wf_case P x n D:=Imp (Eq x (query Wf [n;D])) (wf_result P n D).
Definition typing_case P x n D t A:=Imp (Eq x (query Typing [n;D;t;A])) (typing_result P n D t A).
Definition wf_at P x:=alls 2 (src_bound P)
  (wf_case (up_parameters 2 P) (up 2 x) (Var 1) (Var 0)).
Definition typing_at P x:=alls 4 (src_bound P)
  (typing_case (up_parameters 4 P) (up 4 x) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition joint P x:=And (wf_at P x) (typing_at P x).
Definition property P:=joint (rename_parameters Datatypes.S P) (Var 0).
Lemma wf_point_bounded P n D k E : bounded (wf_point P n D k E).
Proof. unfold wf_point;repeat first [apply ArithmeticContextInsertionSyntax.insertion_bounded|apply fact_bounded|apply bounded_imp|apply bounded_and]. Qed.
Lemma wf_point_rename P n D k E f : rename_formula f (wf_point P n D k E)=
  wf_point (rename_parameters f P) (rename_term f n) (rename_term f D) (rename_term f k) (rename_term f E).
Proof.
  destruct P;unfold wf_point,rename_parameters,map_parameters;cbn [src_bound src_original src_aux scope_bound scope_table repl_bound repl_table lookup_bound lookup_table shift_bound shift_table context_bound context_table out_bound out_original out_aux_bound out_aux base_table insert_table rename_formula];
  rewrite ArithmeticContextInsertionSyntax.insertion_rename,!fact_rename;reflexivity.
Qed.
Lemma wf_point_subst P n D k E f : subst_formula f (wf_point P n D k E)=
  wf_point (subst_parameters f P) (subst_term f n) (subst_term f D) (subst_term f k) (subst_term f E).
Proof.
  destruct P;unfold wf_point,subst_parameters,map_parameters;cbn [src_bound src_original src_aux scope_bound scope_table repl_bound repl_table lookup_bound lookup_table shift_bound shift_table context_bound context_table out_bound out_original out_aux_bound out_aux base_table insert_table subst_formula];
  rewrite ArithmeticContextInsertionSyntax.insertion_subst,!fact_subst;reflexivity.
Qed.
Lemma typing_point_bounded P n D t A k E u B : bounded (typing_point P n D t A k E u B).
Proof. unfold typing_point;repeat first [apply ArithmeticContextInsertionSyntax.insertion_bounded|apply fact_bounded|apply bounded_imp|apply bounded_and]. Qed.
Lemma typing_point_rename P n D t A k E u B f : rename_formula f (typing_point P n D t A k E u B)=
  typing_point (rename_parameters f P) (rename_term f n) (rename_term f D) (rename_term f t) (rename_term f A) (rename_term f k) (rename_term f E) (rename_term f u) (rename_term f B).
Proof.
  destruct P;unfold typing_point,rename_parameters,map_parameters;cbn [src_bound src_original src_aux scope_bound scope_table repl_bound repl_table lookup_bound lookup_table shift_bound shift_table context_bound context_table out_bound out_original out_aux_bound out_aux base_table insert_table rename_formula];
  rewrite ArithmeticContextInsertionSyntax.insertion_rename,!fact_rename;reflexivity.
Qed.
Lemma typing_point_subst P n D t A k E u B f : subst_formula f (typing_point P n D t A k E u B)=
  typing_point (subst_parameters f P) (subst_term f n) (subst_term f D) (subst_term f t) (subst_term f A) (subst_term f k) (subst_term f E) (subst_term f u) (subst_term f B).
Proof.
  destruct P;unfold typing_point,subst_parameters,map_parameters;cbn [src_bound src_original src_aux scope_bound scope_table repl_bound repl_table lookup_bound lookup_table shift_bound shift_table context_bound context_table out_bound out_original out_aux_bound out_aux base_table insert_table subst_formula];
  rewrite ArithmeticContextInsertionSyntax.insertion_subst,!fact_subst;reflexivity.
Qed.
Lemma wf_result_bounded P n D : bounded (wf_result P n D).
Proof. apply alls_bounded,wf_point_bounded. Qed.
Lemma wf_result_rename P n D f : rename_formula f (wf_result P n D)=
  wf_result (rename_parameters f P) (rename_term f n) (rename_term f D).
Proof.
  unfold wf_result;rewrite all_block_rename,wf_point_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity.
Qed.
Lemma wf_result_subst P n D f : subst_formula f (wf_result P n D)=
  wf_result (subst_parameters f P) (subst_term f n) (subst_term f D).
Proof.
  unfold wf_result;rewrite ArithmeticUniversalBlocks.block_subst,wf_point_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity.
Qed.
Lemma typing_result_bounded P n D t A : bounded (typing_result P n D t A).
Proof. apply alls_bounded,typing_point_bounded. Qed.
Lemma typing_result_rename P n D t A f : rename_formula f (typing_result P n D t A)=
  typing_result (rename_parameters f P) (rename_term f n) (rename_term f D) (rename_term f t) (rename_term f A).
Proof.
  unfold typing_result;rewrite all_block_rename,typing_point_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity.
Qed.
Lemma typing_result_subst P n D t A f : subst_formula f (typing_result P n D t A)=
  typing_result (subst_parameters f P) (subst_term f n) (subst_term f D) (subst_term f t) (subst_term f A).
Proof.
  unfold typing_result;rewrite ArithmeticUniversalBlocks.block_subst,typing_point_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity.
Qed.
Lemma wf_case_bounded P x n D : bounded (wf_case P x n D).
Proof. apply bounded_imp;[constructor|apply wf_result_bounded]. Qed.
Lemma wf_case_rename P x n D f : rename_formula f (wf_case P x n D)=
  wf_case (rename_parameters f P) (rename_term f x) (rename_term f n) (rename_term f D).
Proof.
  destruct P;unfold wf_case,rename_parameters,map_parameters,query;cbn [src_bound src_original src_aux scope_bound scope_table repl_bound repl_table lookup_bound lookup_table shift_bound shift_table context_bound context_table out_bound out_original out_aux_bound out_aux base_table insert_table rename_formula];rewrite invoke_rename,wf_result_rename;reflexivity.
Qed.
Lemma wf_case_subst P x n D f : subst_formula f (wf_case P x n D)=
  wf_case (subst_parameters f P) (subst_term f x) (subst_term f n) (subst_term f D).
Proof.
  destruct P;unfold wf_case,subst_parameters,map_parameters,query;cbn [src_bound src_original src_aux scope_bound scope_table repl_bound repl_table lookup_bound lookup_table shift_bound shift_table context_bound context_table out_bound out_original out_aux_bound out_aux base_table insert_table subst_formula];rewrite invoke_subst,wf_result_subst;reflexivity.
Qed.
Lemma typing_case_bounded P x n D t A : bounded (typing_case P x n D t A).
Proof. apply bounded_imp;[constructor|apply typing_result_bounded]. Qed.
Lemma typing_case_rename P x n D t A f : rename_formula f (typing_case P x n D t A)=
  typing_case (rename_parameters f P) (rename_term f x) (rename_term f n) (rename_term f D) (rename_term f t) (rename_term f A).
Proof.
  destruct P;unfold typing_case,rename_parameters,map_parameters,query;cbn [src_bound src_original src_aux scope_bound scope_table repl_bound repl_table lookup_bound lookup_table shift_bound shift_table context_bound context_table out_bound out_original out_aux_bound out_aux base_table insert_table rename_formula];rewrite invoke_rename,typing_result_rename;reflexivity.
Qed.
Lemma typing_case_subst P x n D t A f : subst_formula f (typing_case P x n D t A)=
  typing_case (subst_parameters f P) (subst_term f x) (subst_term f n) (subst_term f D) (subst_term f t) (subst_term f A).
Proof.
  destruct P;unfold typing_case,subst_parameters,map_parameters,query;cbn [src_bound src_original src_aux scope_bound scope_table repl_bound repl_table lookup_bound lookup_table shift_bound shift_table context_bound context_table out_bound out_original out_aux_bound out_aux base_table insert_table subst_formula];rewrite invoke_subst,typing_result_subst;reflexivity.
Qed.
Lemma wf_at_bounded P x : bounded (wf_at P x).
Proof. apply alls_bounded,wf_case_bounded. Qed.
Lemma wf_at_rename P x f : rename_formula f (wf_at P x)=
  wf_at (rename_parameters f P) (rename_term f x).
Proof.
  unfold wf_at;rewrite all_block_rename,wf_case_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity.
Qed.
Lemma wf_at_subst P x f : subst_formula f (wf_at P x)=
  wf_at (subst_parameters f P) (subst_term f x).
Proof.
  unfold wf_at;rewrite ArithmeticUniversalBlocks.block_subst,wf_case_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity.
Qed.
Lemma typing_at_bounded P x : bounded (typing_at P x).
Proof. apply alls_bounded,typing_case_bounded. Qed.
Lemma typing_at_rename P x f : rename_formula f (typing_at P x)=
  typing_at (rename_parameters f P) (rename_term f x).
Proof.
  unfold typing_at;rewrite all_block_rename,typing_case_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity.
Qed.
Lemma typing_at_subst P x f : subst_formula f (typing_at P x)=
  typing_at (subst_parameters f P) (subst_term f x).
Proof.
  unfold typing_at;rewrite ArithmeticUniversalBlocks.block_subst,typing_case_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity.
Qed.
Lemma joint_bounded P x : bounded (joint P x).
Proof. apply bounded_and;[apply wf_at_bounded|apply typing_at_bounded]. Qed.
Lemma joint_rename P x f : rename_formula f (joint P x)=
  joint (rename_parameters f P) (rename_term f x).
Proof.
  unfold joint;cbn [rename_formula];rewrite wf_at_rename,typing_at_rename;reflexivity.
Qed.
Lemma joint_subst P x f : subst_formula f (joint P x)=
  joint (subst_parameters f P) (subst_term f x).
Proof.
  unfold joint;cbn [subst_formula];rewrite wf_at_subst,typing_at_subst;reflexivity.
Qed.
Lemma property_bounded P : bounded (property P).
Proof. apply joint_bounded. Qed.
Lemma property_inst P x : inst x (property P)=joint P x.
Proof. unfold property,inst;rewrite joint_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P f : rename_formula (lift_rename f) (property P)=property (rename_parameters f P).
Proof. unfold property;rewrite joint_rename,parameters_shift;reflexivity. Qed.
End ArithmeticTypingShiftSyntax.
Print Assumptions ArithmeticTypingShiftSyntax.property_bounded.
Print Assumptions ArithmeticTypingShiftSyntax.property_inst.
Print Assumptions ArithmeticTypingShiftSyntax.property_rename.
