(** Bounded original-context induction for lookup insertion. Raw source
    and target Context guards remain independent of auxiliary Wf and Typing. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticSerializationBounds ArithmeticContextInsertionSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
  ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks
  ArithmeticIndexBump ArithmeticIndexBumpTotality ArithmeticLookupShiftSetup ArithmeticLookupShiftCarrier.
Module ArithmeticLookupShiftSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticIndexBump.ArithmeticIndexBump ArithmeticLookupShiftSetup.ArithmeticLookupShiftSetup.
Definition bound P:=Add (insert_bound P) (context_bound P).
Definition point P D n k E i t u j:=
  Imp (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (insert_bound P)) n D k E)
    (Imp (fact (src_table P) (Succ (src_bound P)) Context [n;D])
    (Imp (fact (context_table P) (Succ (context_bound P)) Context [Succ n;E])
    (Imp (fact (src_table P) (Succ (src_bound P)) Lookup [D;i;t])
    (Imp (fact (shift_table P) (Succ (shift_bound P)) Shift [k;t;u])
    (Imp (bump k i j)
    (fact (target_table P) (Succ (target_bound P)) Lookup [E;j;u])))))).
Definition at_code P D:=alls 7 (bound P)
  (point (up_parameters 7 P) (up 7 D) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P:=at_code (rename_parameters Datatypes.S P) (Var 0).
Lemma point_bounded P D n k E i t u j : bounded (point P D n k E i t u j).
Proof. unfold point;repeat first [apply bounded_imp|apply ArithmeticContextInsertionSyntax.insertion_bounded|apply fact_bounded|apply bump_bounded]. Qed.
Lemma at_bounded P D : bounded (at_code P D).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P D n k E i t u j f : rename_formula f (point P D n k E i t u j)=
  point (rename_parameters f P) (rename_term f D) (rename_term f n) (rename_term f k) (rename_term f E)
    (rename_term f i) (rename_term f t) (rename_term f u) (rename_term f j).
Proof.
  destruct P;unfold point,rename_parameters,map_parameters;cbn [src_bound src_table scope_bound scope_table shift_bound shift_table context_bound context_table target_bound target_table insert_bound insert_table aux_bound aux_table rename_formula].
  rewrite ArithmeticContextInsertionSyntax.insertion_rename,!fact_rename,bump_rename;reflexivity.
Qed.
Lemma at_rename P D f : rename_formula f (at_code P D)=at_code (rename_parameters f P) (rename_term f D).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma point_subst P D n k E i t u j f : subst_formula f (point P D n k E i t u j)=
  point (subst_parameters f P) (subst_term f D) (subst_term f n) (subst_term f k) (subst_term f E)
    (subst_term f i) (subst_term f t) (subst_term f u) (subst_term f j).
Proof.
  destruct P;unfold point,subst_parameters,map_parameters;cbn [src_bound src_table scope_bound scope_table shift_bound shift_table context_bound context_table target_bound target_table insert_bound insert_table aux_bound aux_table subst_formula].
  rewrite ArithmeticContextInsertionSyntax.insertion_subst,!fact_subst,bump_subst;reflexivity.
Qed.
Lemma at_subst P D f : subst_formula f (at_code P D)=at_code (subst_parameters f P) (subst_term f D).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P D : inst D (property P)=at_code P D.
Proof. unfold property,inst;rewrite at_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P f : rename_formula (lift_rename f) (property P)=property (rename_parameters f P).
Proof. unfold property;rewrite at_rename,parameters_shift;reflexivity. Qed.
Lemma past_property P : past (property P)=before (property (rename_parameters Datatypes.S P)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G P D n k E i t u j (HM:derives G (conditions P)) (HP:derives G (at_code P D))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (insert_bound P)) n D k E))
  (HD:derives G (fact (src_table P) (Succ (src_bound P)) Context [n;D]))
  (HE:derives G (fact (context_table P) (Succ (context_bound P)) Context [Succ n;E]))
  (HL:derives G (fact (src_table P) (Succ (src_bound P)) Lookup [D;i;t]))
  (HS:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;t;u]))
  (HJ:derives G (bump k i j)) :
  derives G (fact (target_table P) (Succ (target_bound P)) Lookup [E;j;u]).
Proof.
  pose (f:=fun z=>match z with 0=>j|1=>u|2=>t|3=>i|4=>E|5=>k|_=>n end).
  assert (HB:forall z,z<7->derives G (Le (f z) (bound P))).
  { intros [|[|[|[|[|[|[|z]]]]]]] Hz;try lia;unfold f,bound.
    - eapply transitive;[|apply extend_left].
      eapply transitive;[exact (ArithmeticIndexBumpTotality.upper G k i j HJ)|].
      eapply transitive;[apply successor_monotone,reflects;exact (field_bound G _ _ Lookup [D;i;t] 1 HL)|exact (ArithmeticLookupShiftCarrier.source_successor_context G P HM)].
    - eapply transitive;[exact (ArithmeticLookupShiftCarrier.shift_field G P [k;t;u] 2 HM HS)|apply extend_left].
    - eapply transitive;[apply reflects;exact (field_bound G _ _ Lookup [D;i;t] 2 HL)|].
      eapply transitive;[exact (ArithmeticLookupShiftCarrier.source_context_bound G P HM)|apply extend_left].
    - eapply transitive;[apply reflects;exact (field_bound G _ _ Lookup [D;i;t] 1 HL)|].
      eapply transitive;[exact (ArithmeticLookupShiftCarrier.source_context_bound G P HM)|apply extend_left].
    - eapply transitive;[apply reflects;exact (field_bound G _ _ Context [n;D;k;E] 3 HI)|apply extend_right].
    - eapply transitive;[apply reflects;exact (field_bound G _ _ Context [n;D;k;E] 2 HI)|apply extend_right].
    - eapply transitive;[apply reflects;exact (field_bound G _ _ Context [n;D;k;E] 0 HI)|apply extend_right]. }
  pose proof (assigned 7 G (bound P) _ f HB HP) as H;rewrite point_subst,parameters_assign,!assign_up in H.
  exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H HI) HD) HE) HL) HS) HJ).
Defined.
Definition prior G P D d (HP:derives G (before (property P) D)) (HD:derives G (Le (Succ d) D)) : derives G (at_code P d).
Proof. pose proof (use_row G _ D d HP HD) as H;rewrite property_inst in H;exact H. Defined.
End ArithmeticLookupShiftSyntax.
Print Assumptions ArithmeticLookupShiftSyntax.use_at.
