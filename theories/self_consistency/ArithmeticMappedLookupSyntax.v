(** Bounded lookup-transport witness and induction predicate. The target
    lookup and original value Shift are both conclusions. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticEnvironmentMapProgram ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations ArithmeticDigitSubstitution.
Module ArithmeticMappedLookupSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticEnvironmentMapSetup.ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations.ArithmeticEnvironmentMapOperations ArithmeticDigitSubstitution.ArithmeticDigitSubstitution.
Definition get P E i u:=fact (worker_table P) (Succ (worker_bound P)) (slot EnvGet) [E;i;u].
Lemma get_rename P E i u f : rename_formula f (get P E i u)=get (rename_parameters f P) (rename_term f E) (rename_term f i) (rename_term f u).
Proof. unfold get;rewrite fact_rename;reflexivity. Qed.
Lemma get_subst P E i u s : subst_formula s (get P E i u)=get (subst_parameters s P) (subst_term s E) (subst_term s i) (subst_term s u).
Proof. unfold get;rewrite fact_subst;reflexivity. Qed.
Lemma parameters_shift_subst P f : subst_parameters (lift_subst f) (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S (subst_parameters f P).
Proof. unfold rename_parameters,subst_parameters;rewrite !map_parameters_compose;apply map_parameters_ext;intro t;apply lift_shift. Qed.
Definition certificate P Y U k F i u:=BEx (worker_bound P)
 (And (fact (shift_term U) (Succ (shift_term Y)) (slot EnvGet) [shift_term F;shift_term i;Var 0])
  (shifted (rename_parameters Datatypes.S P) (shift_term k) (shift_term u) (Var 0))).
Lemma certificate_bounded P Y U k F i u : bounded (certificate P Y U k F i u).
Proof. apply bounded_ex,bounded_and;apply fact_bounded. Qed.
Lemma certificate_rename P Y U k F i u f : rename_formula f (certificate P Y U k F i u)=
 certificate (rename_parameters f P) (rename_term f Y) (rename_term f U) (rename_term f k) (rename_term f F) (rename_term f i) (rename_term f u).
Proof. unfold certificate,BEx;cbn [rename_formula rename_term];rewrite fact_rename,shifted_rename,parameters_shift,!rename_shift;cbn [map rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Lemma certificate_subst P Y U k F i u s : subst_formula s (certificate P Y U k F i u)=
 certificate (subst_parameters s P) (subst_term s Y) (subst_term s U) (subst_term s k) (subst_term s F) (subst_term s i) (subst_term s u).
Proof. unfold certificate,BEx;cbn [subst_formula subst_term];rewrite fact_subst,shifted_subst,parameters_shift_subst,!lift_shift;cbn [map subst_term lift_subst];rewrite !lift_shift;reflexivity. Qed.
Definition introduce G P Y U k F i u v (BV:derives G (Le v (worker_bound P)))
 (HG:derives G (fact U (Succ Y) (slot EnvGet) [F;i;v])) (HS:derives G (shifted P k u v)) : derives G (certificate P Y U k F i u).
Proof.
 apply (ex_intro _ _ v);cbn [inst subst_formula subst_term replace_zero].
 rewrite fact_subst,shifted_subst,parameters_inst;cbn [map subst_term replace_zero];rewrite !instantiate_shift_term.
 apply and_intro;[exact BV|apply and_intro;assumption].
Defined.
Definition point P Y U k E F i u:=Imp (mapped P k E F) (Imp (get P E i u) (certificate P Y U k F i u)).
Definition at_code P Y U k E:=alls 3 (worker_bound P)
 (point (up_parameters 3 P) (up 3 Y) (up 3 U) (up 3 k) (up 3 E) (Var 2) (Var 1) (Var 0)).
Definition property P Y U k:=at_code (rename_parameters Datatypes.S P) (shift_term Y) (shift_term U) (shift_term k) (Var 0).
Lemma point_bounded P Y U k E F i u : bounded (point P Y U k E F i u).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply fact_bounded|apply certificate_bounded]]. Qed.
Lemma at_bounded P Y U k E : bounded (at_code P Y U k E).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P Y U k E F i u f : rename_formula f (point P Y U k E F i u)=
 point (rename_parameters f P) (rename_term f Y) (rename_term f U) (rename_term f k) (rename_term f E) (rename_term f F) (rename_term f i) (rename_term f u).
Proof. unfold point;cbn [rename_formula];rewrite mapped_rename,get_rename,certificate_rename;reflexivity. Qed.
Lemma point_subst P Y U k E F i u s : subst_formula s (point P Y U k E F i u)=
 point (subst_parameters s P) (subst_term s Y) (subst_term s U) (subst_term s k) (subst_term s E) (subst_term s F) (subst_term s i) (subst_term s u).
Proof. unfold point;cbn [subst_formula];rewrite mapped_subst,get_subst,certificate_subst;reflexivity. Qed.
Lemma at_rename P Y U k E f : rename_formula f (at_code P Y U k E)=
 at_code (rename_parameters f P) (rename_term f Y) (rename_term f U) (rename_term f k) (rename_term f E).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P Y U k E s : subst_formula s (at_code P Y U k E)=
 at_code (subst_parameters s P) (subst_term s Y) (subst_term s U) (subst_term s k) (subst_term s E).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P Y U k E : inst E (property P Y U k)=at_code P Y U k E.
Proof. unfold property,inst;rewrite at_subst,parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename P Y U k f : rename_formula (lift_rename f) (property P Y U k)=
 property (rename_parameters f P) (rename_term f Y) (rename_term f U) (rename_term f k).
Proof. unfold property;rewrite at_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Lemma past_property P Y U k : past (property P Y U k)=
 before (property (rename_parameters Datatypes.S P) (shift_term Y) (shift_term U) (shift_term k)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition prior_value G P Y U k E a (HP:derives G (before (property P Y U k) E)) (HA:derives G (Le (Succ a) E)) : derives G (at_code P Y U k a).
Proof. pose proof (use_row G _ E a HP HA) as H;rewrite property_inst in H;exact H. Defined.
Definition get_field G P E i u j (H:derives G (get P E i u)) : derives G (Le (nth j [E;i;u] Zero) (worker_bound P)).
Proof. apply reflects;exact (field_bound G (worker_table P) (Succ (worker_bound P)) (slot EnvGet) [E;i;u] j H). Defined.
Definition use_at G P Y U k E F i u (HP:derives G (at_code P Y U k E)) (BF:derives G (Le F (worker_bound P)))
 (HI:derives G (mapped P k E F)) (HG:derives G (get P E i u)) : derives G (certificate P Y U k F i u).
Proof.
 pose (a:=fun z=>match z with 0=>u|1=>i|_=>F end).
 assert (HA:forall z,z<3->derives G (Le (a z) (worker_bound P))).
 { intros [|[|[|z]]] Hz;try lia;unfold a;[exact (get_field G P E i u 2 HG)|exact (get_field G P E i u 1 HG)|exact BF]. }
 pose proof (assigned 3 G (worker_bound P) _ a HA HP) as H;rewrite point_subst,parameters_assign,!assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ H HI) HG).
Defined.
Definition environment_equal G P Y U k F i u q (HE:derives G (Eq F q))
 (H:derives G (certificate P Y U k F i u)) : derives G (certificate P Y U k q i u).
Proof.
 pose proof (eq_subst G F q (certificate (rename_parameters Datatypes.S P) (shift_term Y) (shift_term U) (shift_term k) (Var 0) (shift_term i) (shift_term u))) as D.
 unfold inst in D;rewrite !certificate_subst,!parameters_inst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D;exact (D HE H).
Defined.
Definition index_equal G P Y U k F i u q (HE:derives G (Eq i q))
 (H:derives G (certificate P Y U k F i u)) : derives G (certificate P Y U k F q u).
Proof.
 pose proof (eq_subst G i q (certificate (rename_parameters Datatypes.S P) (shift_term Y) (shift_term U) (shift_term k) (shift_term F) (Var 0) (shift_term u))) as D.
 unfold inst in D;rewrite !certificate_subst,!parameters_inst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D;exact (D HE H).
Defined.
Definition input_equal G P Y U k F i u q (HE:derives G (Eq u q))
 (H:derives G (certificate P Y U k F i u)) : derives G (certificate P Y U k F i q).
Proof.
 pose proof (eq_subst G u q (certificate (rename_parameters Datatypes.S P) (shift_term Y) (shift_term U) (shift_term k) (shift_term F) (shift_term i) (Var 0))) as D.
 unfold inst in D;rewrite !certificate_subst,!parameters_inst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D;exact (D HE H).
Defined.
End ArithmeticMappedLookupSyntax.
Print Assumptions ArithmeticMappedLookupSyntax.use_at.
Print Assumptions ArithmeticMappedLookupSyntax.introduce.
