(** Original-context induction simultaneously establishes every insertion's
    envelope and raw target Context. All quantifiers range over literal carriers. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
  ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticBinaryConstructors
  ArithmeticContextInsertionSyntax ArithmeticFiniteComprehension ArithmeticFiniteSets ArithmeticFiniteSetActions.
From PTSrk.SelfConsistency Require Import ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticPairEnvelope ArithmeticCallEnvelope
  ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticPrefixRules ArithmeticContextInsertionBounds ArithmeticInsertionScopeSetup.
Module ArithmeticInsertionScopeSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFiniteComprehension.ArithmeticFiniteComprehension
  ArithmeticFiniteSets.ArithmeticFiniteSets ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Import ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
  ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticInsertionScopeSetup.ArithmeticInsertionScopeSetup.
Definition result P D n E:=And (envelope (ArithmeticContextInsertionBounds.exponent (src_bound P) D) E)
  (fact (context_table P) (Succ (context_bound P)) Context [Succ n;E]).
Definition point P D n k E:=
  Imp (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (insert_bound P)) n D k E)
    (Imp (fact (src_table P) (Succ (src_bound P)) Context [n;D]) (result P D n E)).
Definition at_code P D:=alls 3 (insert_bound P)
  (point (up_parameters 3 P) (up 3 D) (Var 2) (Var 1) (Var 0)).
Definition property P:=at_code (rename_parameters Datatypes.S P) (Var 0).
Lemma result_bounded P D n E : bounded (result P D n E).
Proof. apply bounded_and;[constructor|apply fact_bounded]. Qed.
Lemma point_bounded P D n k E : bounded (point P D n k E).
Proof. apply bounded_imp;[apply ArithmeticContextInsertionSyntax.insertion_bounded|apply bounded_imp;[apply fact_bounded|apply result_bounded]]. Qed.
Lemma at_bounded P D : bounded (at_code P D).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma result_rename P D n E f : rename_formula f (result P D n E)=
  result (rename_parameters f P) (rename_term f D) (rename_term f n) (rename_term f E).
Proof.
  destruct P;unfold result,rename_parameters,map_parameters;cbn [src_bound src_table shift_bound shift_table context_bound context_table insert_bound insert_table aux_bound aux_table base_table rename_formula].
  rewrite envelope_rename,ArithmeticContextInsertionBounds.exponent_rename,fact_rename;reflexivity.
Qed.
Lemma result_subst P D n E f : subst_formula f (result P D n E)=
  result (subst_parameters f P) (subst_term f D) (subst_term f n) (subst_term f E).
Proof.
  destruct P;unfold result,subst_parameters,map_parameters,envelope;cbn [src_bound src_table shift_bound shift_table context_bound context_table insert_bound insert_table aux_bound aux_table base_table subst_formula subst_term].
  rewrite ArithmeticContextInsertionBounds.exponent_subst,fact_subst;reflexivity.
Qed.
Lemma point_rename P D n k E f : rename_formula f (point P D n k E)=
  point (rename_parameters f P) (rename_term f D) (rename_term f n) (rename_term f k) (rename_term f E).
Proof.
  unfold point;cbn [rename_formula];rewrite ArithmeticContextInsertionSyntax.insertion_rename,fact_rename,result_rename;reflexivity.
Qed.
Lemma point_subst P D n k E f : subst_formula f (point P D n k E)=
  point (subst_parameters f P) (subst_term f D) (subst_term f n) (subst_term f k) (subst_term f E).
Proof.
  unfold point;cbn [subst_formula];rewrite ArithmeticContextInsertionSyntax.insertion_subst,fact_subst,result_subst;reflexivity.
Qed.
Lemma at_rename P D f : rename_formula f (at_code P D)=at_code (rename_parameters f P) (rename_term f D).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P D f : subst_formula f (at_code P D)=at_code (subst_parameters f P) (subst_term f D).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P D : inst D (property P)=at_code P D.
Proof. unfold property,inst;rewrite at_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P f : rename_formula (lift_rename f) (property P)=property (rename_parameters f P).
Proof. unfold property;rewrite at_rename,parameters_shift;reflexivity. Qed.
Lemma past_property P : past (property P)=before (property (rename_parameters Datatypes.S P)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G P D n k E (H:derives G (at_code P D))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (insert_bound P)) n D k E))
  (HD:derives G (fact (src_table P) (Succ (src_bound P)) Context [n;D])) : derives G (result P D n E).
Proof.
  pose (f:=fun j=>match j with 0=>E|1=>k|_=>n end).
  assert (HB:forall j,j<3->derives G (Le (f j) (insert_bound P))).
  { intros [|[|[|j]]] Hj;try lia;unfold f;apply reflects;
      first [exact (field_bound G _ _ Context [n;D;k;E] 3 HI)|
        exact (field_bound G _ _ Context [n;D;k;E] 2 HI)|exact (field_bound G _ _ Context [n;D;k;E] 0 HI)]. }
  pose proof (assigned 3 G (insert_bound P) _ f HB H) as HH;rewrite point_subst,parameters_assign,!assign_up in HH.
  exact (imp_elim _ _ _ (imp_elim _ _ _ HH HI) HD).
Defined.
Definition prior G P D d (HP:derives G (before (property P) D)) (HD:derives G (Le (Succ d) D)) : derives G (at_code P d).
Proof. pose proof (use_row G _ D d HP HD) as H;rewrite property_inst in H;exact H. Defined.
Definition D_equal G P D n k E D' (HE:derives G (Eq D D'))
  (HP:derives G (point P D n k E)) : derives G (point P D' n k E).
Proof.
  pose proof (eq_subst G D D' (point (rename_parameters Datatypes.S P) (Var 0) (shift_term n) (shift_term k) (shift_term E))) as H.
  unfold inst in H;rewrite !point_subst,!parameters_inst in H;cbn [subst_term replace_zero] in H;
    rewrite !instantiate_shift_term in H;exact (H HE HP).
Defined.
Definition n_equal G P D n k E n' (HE:derives G (Eq n n'))
  (HP:derives G (point P D n k E)) : derives G (point P D n' k E).
Proof.
  pose proof (eq_subst G n n' (point (rename_parameters Datatypes.S P) (shift_term D) (Var 0) (shift_term k) (shift_term E))) as H.
  unfold inst in H;rewrite !point_subst,!parameters_inst in H;cbn [subst_term replace_zero] in H;
    rewrite !instantiate_shift_term in H;exact (H HE HP).
Defined.
Definition k_equal G P D n k E k' (HE:derives G (Eq k k'))
  (HP:derives G (point P D n k E)) : derives G (point P D n k' E).
Proof.
  pose proof (eq_subst G k k' (point (rename_parameters Datatypes.S P) (shift_term D) (shift_term n) (Var 0) (shift_term E))) as H.
  unfold inst in H;rewrite !point_subst,!parameters_inst in H;cbn [subst_term replace_zero] in H;
    rewrite !instantiate_shift_term in H;exact (H HE HP).
Defined.
Definition E_equal G P D n k E E' (HE:derives G (Eq E E'))
  (HP:derives G (point P D n k E)) : derives G (point P D n k E').
Proof.
  pose proof (eq_subst G E E' (point (rename_parameters Datatypes.S P) (shift_term D) (shift_term n) (shift_term k) (Var 0))) as H.
  unfold inst in H;rewrite !point_subst,!parameters_inst in H;cbn [subst_term replace_zero] in H;
    rewrite !instantiate_shift_term in H;exact (H HE HP).
Defined.
Definition fields_equal G P D D' n n' k k' E E'
  (HD:derives G (Eq D D')) (HN:derives G (Eq n n')) (HK:derives G (Eq k k')) (HE:derives G (Eq E E'))
  (HP:derives G (point P D n k E)) : derives G (point P D' n' k' E').
Proof.
  eapply E_equal;[exact HE|eapply k_equal;[exact HK|eapply n_equal;[exact HN|eapply D_equal;[exact HD|exact HP]]]].
Defined.
End ArithmeticInsertionScopeSyntax.
Print Assumptions ArithmeticInsertionScopeSyntax.use_at.
Print Assumptions ArithmeticInsertionScopeSyntax.fields_equal.
