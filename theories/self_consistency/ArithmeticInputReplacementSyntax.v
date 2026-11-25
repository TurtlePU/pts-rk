(** Construct input-shift cancellation through actual environment insertion.
    Unlike accepted-output coherence, this property concludes the original
    destination Replace fact. Its source-code induction has five cases. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticEnvironmentInsertionProgram ArithmeticInsertionShiftSyntax ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionBounds ArithmeticWorkerConstructionOperations.
Module ArithmeticInputReplacementSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax.ArithmeticWorkerConstructionSyntax.
Definition insertion_bound P:=ArithmeticInsertionShiftSyntax.limit (range_bound P).
Definition insertion_model P J:=ArithmeticEnvironmentInsertionProgram.model (insertion_bound P) J (Succ (insertion_bound P)).
Definition conditions P J:=And (ArithmeticWorkerConstructionSetup.conditions P) (insertion_model P J).
Lemma insertion_bound_rename P f : rename_term f (insertion_bound P)=insertion_bound (rename_parameters f P).
Proof. unfold insertion_bound;rewrite ArithmeticInsertionShiftSyntax.limit_rename;reflexivity. Qed.
Lemma insertion_bound_subst P f : subst_term f (insertion_bound P)=insertion_bound (subst_parameters f P).
Proof. unfold insertion_bound;rewrite ArithmeticInsertionShiftSyntax.limit_subst;reflexivity. Qed.
Lemma insertion_model_rename P J f : rename_formula f (insertion_model P J)=insertion_model (rename_parameters f P) (rename_term f J).
Proof. unfold insertion_model;rewrite ArithmeticEnvironmentInsertionProgram.model_rename;cbn [rename_term];rewrite insertion_bound_rename;reflexivity. Qed.
Lemma conditions_rename P J f : rename_formula f (conditions P J)=conditions (rename_parameters f P) (rename_term f J).
Proof. unfold conditions;cbn [rename_formula];rewrite ArithmeticWorkerConstructionSetup.conditions_rename,insertion_model_rename;reflexivity. Qed.
Definition core_conditions G P J (HM:derives G (conditions P J)) : derives G (ArithmeticWorkerConstructionSetup.conditions P).
Proof. eapply and_left;exact HM. Defined.
Definition insert_model G P J (HM:derives G (conditions P J)) : derives G (insertion_model P J).
Proof. eapply and_right;exact HM. Defined.
Definition source_call P r n E t u:=fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;t;u].
Definition target_call P r n E t u:=fact (destination_table P) (Succ (destination_bound P)) (slot Replace) [r;n;E;t;u].
Definition inserted P J k E F:=ArithmeticEnvironmentInsertionProgram.fact J (Succ (insertion_bound P)) k E F.
Lemma source_call_rename P r n E t u f : rename_formula f (source_call P r n E t u)=source_call (rename_parameters f P) (rename_term f r) (rename_term f n) (rename_term f E) (rename_term f t) (rename_term f u).
Proof. unfold source_call;rewrite fact_rename;reflexivity. Qed.
Lemma source_call_subst P r n E t u f : subst_formula f (source_call P r n E t u)=source_call (subst_parameters f P) (subst_term f r) (subst_term f n) (subst_term f E) (subst_term f t) (subst_term f u).
Proof. unfold source_call;rewrite fact_subst;reflexivity. Qed.
Lemma target_call_rename P r n E t u f : rename_formula f (target_call P r n E t u)=target_call (rename_parameters f P) (rename_term f r) (rename_term f n) (rename_term f E) (rename_term f t) (rename_term f u).
Proof. unfold target_call;rewrite fact_rename;reflexivity. Qed.
Lemma target_call_subst P r n E t u f : subst_formula f (target_call P r n E t u)=target_call (subst_parameters f P) (subst_term f r) (subst_term f n) (subst_term f E) (subst_term f t) (subst_term f u).
Proof. unfold target_call;rewrite fact_subst;reflexivity. Qed.
Lemma inserted_rename P J k E F f : rename_formula f (inserted P J k E F)=inserted (rename_parameters f P) (rename_term f J) (rename_term f k) (rename_term f E) (rename_term f F).
Proof. unfold inserted;rewrite ArithmeticEnvironmentInsertionProgram.fact_rename;cbn [rename_term];rewrite insertion_bound_rename;reflexivity. Qed.
Lemma inserted_subst P J k E F f : subst_formula f (inserted P J k E F)=inserted (subst_parameters f P) (subst_term f J) (subst_term f k) (subst_term f E) (subst_term f F).
Proof. unfold inserted;rewrite ArithmeticEnvironmentInsertionProgram.fact_subst;cbn [subst_term];rewrite insertion_bound_subst;reflexivity. Qed.
Definition point P J t r n E u k F s:=Imp (source_call P r n E t u)
 (Imp (Le k n) (Imp (rooted P n F) (Imp (inserted P J k E F)
 (Imp (shifted P k t s) (target_call P r n F s u))))).
Definition at_code P J t:=alls 7 (range_bound P)
 (point (up_parameters 7 P) (up 7 J) (up 7 t) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P J:=at_code (rename_parameters Datatypes.S P) (shift_term J) (Var 0).
Lemma point_bounded P J t r n E u k F s : bounded (point P J t r n E u k F s).
Proof. unfold point;apply bounded_imp;[apply fact_bounded|];apply bounded_imp;[constructor|];apply bounded_imp;[apply rooted_bounded|];apply bounded_imp;[apply fact_bounded|];apply bounded_imp;apply fact_bounded. Qed.
Lemma at_bounded P J t : bounded (at_code P J t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P J t r n E u k F s f : rename_formula f (point P J t r n E u k F s)=point (rename_parameters f P) (rename_term f J) (rename_term f t) (rename_term f r) (rename_term f n) (rename_term f E) (rename_term f u) (rename_term f k) (rename_term f F) (rename_term f s).
Proof. unfold point;cbn [rename_formula];rewrite source_call_rename,rooted_rename,inserted_rename,shifted_rename,target_call_rename;reflexivity. Qed.
Lemma point_subst P J t r n E u k F s f : subst_formula f (point P J t r n E u k F s)=point (subst_parameters f P) (subst_term f J) (subst_term f t) (subst_term f r) (subst_term f n) (subst_term f E) (subst_term f u) (subst_term f k) (subst_term f F) (subst_term f s).
Proof. unfold point;cbn [subst_formula];rewrite source_call_subst,rooted_subst,inserted_subst,shifted_subst,target_call_subst;reflexivity. Qed.
Lemma at_rename P J t f : rename_formula f (at_code P J t)=at_code (rename_parameters f P) (rename_term f J) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,range_bound_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P J t f : subst_formula f (at_code P J t)=at_code (subst_parameters f P) (subst_term f J) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,range_bound_subst,up_parameters_subst,!lifted_up;cbn [subst_term ArithmeticGroundHornSyntax.lifts lift_subst];reflexivity. Qed.
Lemma property_inst P J t : inst t (property P J)=at_code P J t.
Proof. unfold property,inst;rewrite at_subst,parameters_inst,instantiate_shift_term;reflexivity. Qed.
Lemma property_rename P J f : rename_formula (lift_rename f) (property P J)=property (rename_parameters f P) (rename_term f J).
Proof. unfold property;rewrite at_rename,parameters_shift,rename_shift;reflexivity. Qed.
Lemma past_property P J : past (property P J)=before (property (rename_parameters Datatypes.S P) (shift_term J)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition prior_value G P J t a (HP:derives G (before (property P J) t)) (HA:derives G (Le (Succ a) t)) : derives G (at_code P J a).
Proof. pose proof (use_row G _ t a HP HA) as H;rewrite property_inst in H;exact H. Defined.
Definition use_at G P J t r n E u k F s (HM:derives G (conditions P J)) (HP:derives G (at_code P J t))
 (HF:derives G (source_call P r n E t u)) (HK:derives G (Le k n))
 (HR:derives G (rooted P n F)) (HI:derives G (inserted P J k E F))
 (HS:derives G (shifted P k t s)) (BS:derives G (Le s (range_bound P))) : derives G (target_call P r n F s u).
Proof.
 pose proof (core_conditions G P J HM) as HC.
 pose (a:=fun z=>match z with 0=>s|1=>F|2=>k|3=>u|4=>E|5=>n|_=>r end).
 assert (HA:forall z,z<7->derives G (Le (a z) (range_bound P))).
 { intros [|[|[|[|[|[|[|z]]]]]]] Hz;try lia;unfold a.
   - exact BS.
   - exact (ArithmeticWorkerConstructionOperations.state_bound G P n F HC HR).
   - eapply transitive;[exact HK|exact (ArithmeticWorkerConstructionBounds.source_field G P Replace _ 1 HC HF)].
   - exact (ArithmeticWorkerConstructionBounds.source_field G P Replace _ 4 HC HF).
   - exact (ArithmeticWorkerConstructionBounds.source_field G P Replace _ 2 HC HF).
   - exact (ArithmeticWorkerConstructionBounds.source_field G P Replace _ 1 HC HF).
   - exact (ArithmeticWorkerConstructionBounds.source_field G P Replace _ 0 HC HF). }
 pose proof (assigned 7 G (range_bound P) _ a HA HP) as H;rewrite point_subst,parameters_assign,!assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H HF) HK) HR) HI) HS).
Defined.
End ArithmeticInputReplacementSyntax.
Print Assumptions ArithmeticInputReplacementSyntax.use_at.
