(** Lookup transport through simultaneous input insertion and value renaming.
    Both index branches construct the bounded destination value and its Shift. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticEnvironmentMapProgram ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations ArithmeticEnvironmentAlignmentSetup ArithmeticMappedLookupSyntax.
Module ArithmeticAlignedLookupSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticEnvironmentMapSetup.ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations.ArithmeticEnvironmentMapOperations ArithmeticEnvironmentAlignmentSetup.ArithmeticEnvironmentAlignmentSetup ArithmeticMappedLookupSyntax.ArithmeticMappedLookupSyntax.
Definition result P Y U k j F i u:=And
 (Imp (Le (Succ i) j) (certificate P Y U k F i u))
 (Imp (Le j i) (certificate P Y U k F (Succ i) u)).
Definition point P Y U k i j E F u:=Imp (aligned P j k E F) (Imp (get P E i u) (result P Y U k j F i u)).
Definition at_code P Y U k i:=alls 4 (worker_bound P)
 (point (up_parameters 4 P) (up 4 Y) (up 4 U) (up 4 k) (up 4 i) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P Y U k:=at_code (rename_parameters Datatypes.S P) (shift_term Y) (shift_term U) (shift_term k) (Var 0).
Lemma result_bounded P Y U k j F i u : bounded (result P Y U k j F i u).
Proof. apply bounded_and;apply bounded_imp;[constructor|apply certificate_bounded|constructor|apply certificate_bounded]. Qed.
Lemma point_bounded P Y U k i j E F u : bounded (point P Y U k i j E F u).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply fact_bounded|apply result_bounded]]. Qed.
Lemma at_bounded P Y U k i : bounded (at_code P Y U k i).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma result_rename P Y U k j F i u f : rename_formula f (result P Y U k j F i u)=
 result (rename_parameters f P) (rename_term f Y) (rename_term f U) (rename_term f k) (rename_term f j) (rename_term f F) (rename_term f i) (rename_term f u).
Proof. unfold result;cbn [rename_formula rename_term];rewrite !certificate_rename;reflexivity. Qed.
Lemma result_subst P Y U k j F i u s : subst_formula s (result P Y U k j F i u)=
 result (subst_parameters s P) (subst_term s Y) (subst_term s U) (subst_term s k) (subst_term s j) (subst_term s F) (subst_term s i) (subst_term s u).
Proof. unfold result;cbn [subst_formula subst_term];rewrite !certificate_subst;reflexivity. Qed.
Lemma point_rename P Y U k i j E F u f : rename_formula f (point P Y U k i j E F u)=
 point (rename_parameters f P) (rename_term f Y) (rename_term f U) (rename_term f k) (rename_term f i) (rename_term f j) (rename_term f E) (rename_term f F) (rename_term f u).
Proof. unfold point;cbn [rename_formula];rewrite aligned_rename,get_rename,result_rename;reflexivity. Qed.
Lemma point_subst P Y U k i j E F u s : subst_formula s (point P Y U k i j E F u)=
 point (subst_parameters s P) (subst_term s Y) (subst_term s U) (subst_term s k) (subst_term s i) (subst_term s j) (subst_term s E) (subst_term s F) (subst_term s u).
Proof. unfold point;cbn [subst_formula];rewrite aligned_subst,get_subst,result_subst;reflexivity. Qed.
Lemma at_rename P Y U k i f : rename_formula f (at_code P Y U k i)=
 at_code (rename_parameters f P) (rename_term f Y) (rename_term f U) (rename_term f k) (rename_term f i).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P Y U k i s : subst_formula s (at_code P Y U k i)=
 at_code (subst_parameters s P) (subst_term s Y) (subst_term s U) (subst_term s k) (subst_term s i).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P Y U k i : inst i (property P Y U k)=at_code P Y U k i.
Proof. unfold property,inst;rewrite at_subst,parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename P Y U k f : rename_formula (lift_rename f) (property P Y U k)=
 property (rename_parameters f P) (rename_term f Y) (rename_term f U) (rename_term f k).
Proof. unfold property;rewrite at_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Lemma parameters_next P : subst_parameters next_subst (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S P.
Proof. unfold rename_parameters,subst_parameters;rewrite map_parameters_compose;apply map_parameters_ext;intro t;apply next_shift. Qed.
Lemma property_next P Y U k : subst_formula next_subst (property P Y U k)=
 at_code (rename_parameters Datatypes.S P) (shift_term Y) (shift_term U) (shift_term k) (Succ (Var 0)).
Proof. unfold property;rewrite at_subst,parameters_next,!next_shift;reflexivity. Qed.
Definition use_at G P Y U k i j E F u (HP:derives G (at_code P Y U k i))
 (BJ:derives G (Le j (worker_bound P))) (BF:derives G (Le F (worker_bound P)))
 (HI:derives G (aligned P j k E F)) (HG:derives G (get P E i u)) : derives G (result P Y U k j F i u).
Proof.
 pose (a:=fun z=>match z with 0=>u|1=>F|2=>E|_=>j end).
 assert (HA:forall z,z<4->derives G (Le (a z) (worker_bound P))).
 { intros [|[|[|[|z]]]] Hz;try lia;unfold a;[exact (get_field G P E i u 2 HG)|exact BF|exact (get_field G P E i u 0 HG)|exact BJ]. }
 pose proof (assigned 4 G (worker_bound P) _ a HA HP) as H;rewrite point_subst,parameters_assign,!assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ H HI) HG).
Defined.
Definition cutoff_equal G P Y U k j F i u q (HE:derives G (Eq j q)) (H:derives G (result P Y U k j F i u)) : derives G (result P Y U k q F i u).
Proof. pose proof (eq_subst G j q (result (rename_parameters Datatypes.S P) (shift_term Y) (shift_term U) (shift_term k) (Var 0) (shift_term F) (shift_term i) (shift_term u))) as D.
 unfold inst in D;rewrite !result_subst,!parameters_inst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D;exact (D HE H). Defined.
Definition environment_equal G P Y U k j F i u q (HE:derives G (Eq F q)) (H:derives G (result P Y U k j F i u)) : derives G (result P Y U k j q i u).
Proof. pose proof (eq_subst G F q (result (rename_parameters Datatypes.S P) (shift_term Y) (shift_term U) (shift_term k) (shift_term j) (Var 0) (shift_term i) (shift_term u))) as D.
 unfold inst in D;rewrite !result_subst,!parameters_inst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D;exact (D HE H). Defined.
End ArithmeticAlignedLookupSyntax.
Print Assumptions ArithmeticAlignedLookupSyntax.use_at.
