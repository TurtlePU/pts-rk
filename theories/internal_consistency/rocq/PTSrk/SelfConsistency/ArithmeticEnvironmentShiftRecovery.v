(** Recover every actual EnvShift under its literal head ceiling.  The target
    syntax capacity is polynomial in that ceiling, independently of the source. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticBinaryConstructors ArithmeticBoundedQuantifierBlocks ArithmeticCallBounds ArithmeticCallCongruence ArithmeticCallSyntax ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticDigitBounds ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticEquality ArithmeticFactTransport ArithmeticFormulaActions ArithmeticGroundHornSyntax ArithmeticHereditaryConstructors ArithmeticHereditaryFacts ArithmeticHereditaryProgram ArithmeticInductionSyntax ArithmeticLocalAssignments ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticPrefixRules ArithmeticQuantifierBlocks ArithmeticRelativeHornActions ArithmeticRelativeHornArguments ArithmeticRelativeHornCases ArithmeticRelativeHornSyntax ArithmeticScopePolynomialRecovery ArithmeticShiftHeadRecovery ArithmeticStrongInduction ArithmeticStructuralCallBounds ArithmeticSuccessorDeductions ArithmeticUniversalBlocks.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedClauseSyntax.
Module ArithmeticEnvironmentShiftRecovery.
Import ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticDigitBounds.ArithmeticDigitBounds
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Definition syntax_limit D:=ArithmeticScopePolynomialRecovery.capacity (invoke Shift [Zero;D;D]).
Lemma syntax_limit_rename D f : rename_term f (syntax_limit D)=syntax_limit (rename_term f D).
Proof. unfold syntax_limit;rewrite ArithmeticScopePolynomialRecovery.capacity_rename,invoke_rename;reflexivity. Qed.
Lemma syntax_limit_subst D f : subst_term f (syntax_limit D)=syntax_limit (subst_term f D).
Proof. unfold syntax_limit;rewrite ArithmeticScopePolynomialRecovery.capacity_subst,invoke_subst;reflexivity. Qed.
Definition shifted U V E F:=ArithmeticHereditaryFacts.fact U (Succ V) EnvShift [E;F].
Definition point V U D Q E F:=Imp (shifted U V E F)
 (Imp (Le (query EnvShift [E;F]) D) (shifted Q D E F)).
Definition at_code V U D Q E:=ArithmeticBoundedQuantifierBlocks.alls 1 V
 (point (up 1 V) (up 1 U) (up 1 D) (up 1 Q) (up 1 E) (Var 0)).
Definition property V U D Q:=at_code (shift_term V) (shift_term U) (shift_term D) (shift_term Q) (Var 0).
Lemma at_bounded V U D Q E : bounded (at_code V U D Q E).
Proof. apply alls_bounded,bounded_imp;[apply fact_bounded|apply bounded_imp;[constructor|apply fact_bounded]]. Qed.
Lemma shifted_rename U V E F f : rename_formula f (shifted U V E F)=shifted (rename_term f U) (rename_term f V) (rename_term f E) (rename_term f F).
Proof. unfold shifted,ArithmeticHereditaryFacts.fact;rewrite fact_rename;reflexivity. Qed.
Lemma shifted_subst U V E F f : subst_formula f (shifted U V E F)=shifted (subst_term f U) (subst_term f V) (subst_term f E) (subst_term f F).
Proof. unfold shifted,ArithmeticHereditaryFacts.fact;rewrite fact_subst;reflexivity. Qed.
Lemma point_rename V U D Q E F f : rename_formula f (point V U D Q E F)=point (rename_term f V) (rename_term f U) (rename_term f D) (rename_term f Q) (rename_term f E) (rename_term f F).
Proof. unfold point;cbn [rename_formula];rewrite !shifted_rename;unfold query;rewrite invoke_rename;reflexivity. Qed.
Lemma point_subst V U D Q E F f : subst_formula f (point V U D Q E F)=point (subst_term f V) (subst_term f U) (subst_term f D) (subst_term f Q) (subst_term f E) (subst_term f F).
Proof. unfold point;cbn [subst_formula];rewrite !shifted_subst;unfold query;rewrite invoke_subst;reflexivity. Qed.
Lemma at_rename V U D Q E f : rename_formula f (at_code V U D Q E)=at_code (rename_term f V) (rename_term f U) (rename_term f D) (rename_term f Q) (rename_term f E).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;reflexivity. Qed.
Lemma at_subst V U D Q E f : subst_formula f (at_code V U D Q E)=at_code (subst_term f V) (subst_term f U) (subst_term f D) (subst_term f Q) (subst_term f E).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;reflexivity. Qed.
Lemma property_inst V U D Q E : inst E (property V U D Q)=at_code V U D Q E.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename V U D Q f : rename_formula (lift_rename f) (property V U D Q)=property (rename_term f V) (rename_term f U) (rename_term f D) (rename_term f Q).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property V U D Q : past (property V U D Q)=before (property (shift_term V) (shift_term U) (shift_term D) (shift_term Q)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G V U D Q E F (HP:derives G (at_code V U D Q E))
 (HF:derives G (shifted U V E F)) (HB:derives G (Le (query EnvShift [E;F]) D)) : derives G (shifted Q D E F).
Proof.
 assert (HN:forall z,z<1->derives G (Le F V)) by
 (intros;apply reflects;exact (field_bound G U (Succ V) (slot EnvShift) [E;F] 1 HF)).
 pose proof (assigned 1 G V _ (fun _=>F) HN HP) as H;rewrite point_subst,!assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ H HF) HB).
Defined.
Definition prior_value G V U D Q E F (HP:derives G (before (property V U D Q) E))
 (HF:derives G (Le (Succ F) E)) : derives G (at_code V U D Q F).
Proof. pose proof (use_row G _ E F HP HF) as H;rewrite property_inst in H;exact H. Defined.
Definition query_equal G D E H F K (HE:derives G (Eq E H)) (HF:derives G (Eq F K))
 (HB:derives G (Le (query EnvShift [H;K]) D)) : derives G (Le (query EnvShift [E;F]) D).
Proof. eapply left_equality;[apply symmetry;exact (ArithmeticFactTransport.call_equal G (slot EnvShift) [E;F] [H;K] (HE,(HF,tt)))|exact HB]. Defined.
Definition shift_equal G Q D E H F K (HE:derives G (Eq E H)) (HF:derives G (Eq F K))
 (HS:derives G (shifted Q D E F)) : derives G (shifted Q D H K).
Proof. exact (ArithmeticFactTransport.transport G Q (Succ D) (slot EnvShift) [E;F] [H;K] (HE,(HF,tt)) HS). Defined.
Definition child_bound G E a F b : derives G (Le (query EnvShift [E;F]) (query EnvShift [binary GExtend E a;binary GExtend F b])).
Proof. apply pair_monotone;[apply reflexive|apply pair_monotone;[apply forget_successor,first_bound|apply pair_monotone;[apply forget_successor,first_bound|apply reflexive]]]. Defined.
Definition entry_bound G D E a F b (HB:derives G (Le (query EnvShift [binary GExtend E a;binary GExtend F b]) D)) :
 derives G (Le (invoke Shift [Zero;a;b]) (invoke Shift [Zero;D;D])).
Proof.
 apply pair_monotone;[apply reflexive|apply pair_monotone;[apply reflexive|apply pair_monotone;[|apply pair_monotone;[|apply reflexive]]]].
 - eapply transitive;[apply forget_successor,second_bound|exact (ArithmeticHereditaryConstructors.head_field G D EnvShift [binary GExtend E a;binary GExtend F b] 0 HB)].
 - eapply transitive;[apply forget_successor,second_bound|exact (ArithmeticHereditaryConstructors.head_field G D EnvShift [binary GExtend E a;binary GExtend F b] 1 HB)].
Defined.
Definition empty_branch G B R V U W T D Q E F
 (HM:derives G (ArithmeticHereditaryFacts.model D T (Succ W) Q (Succ D)))
 (HB:derives G (Le (query EnvShift [E;F]) D)) :
 branch shift_empty G V R (Succ B) U (Succ V) (query EnvShift [E;F]) (shifted Q D E F).
Proof.
 unfold branch;rewrite raise_zero.
 match goal with |-derives ?C _=>
 pose proof (argument C shift_empty R (Succ B) U (Succ V) (slot EnvShift) [atom GEmpty;atom GEmpty] [E;F] 0 eq_refl (here _ _)) as HE;
 pose proof (argument C shift_empty R (Succ B) U (Succ V) (slot EnvShift) [atom GEmpty;atom GEmpty] [E;F] 1 eq_refl (here _ _)) as HF end.
 cbn [nth local_count] in HE,HF;unfold up in HE,HF;rewrite term_identity in HE,HF.
 eapply shift_equal;[exact HE|exact HF|].
 eapply ArithmeticHereditaryConstructors.shift_empty;[relax HM|eapply query_equal;[exact HE|exact HF|relax HB]].
Defined.
Definition extension_branch G B R V U W T D Q E F
 (MR:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
 (HM:derives G (ArithmeticHereditaryFacts.model D T (Succ W) Q (Succ D)))
 (HC:derives G (Le (syntax_limit D) W))
 (HP:derives G (before (property V U D Q) E)) (HB:derives G (Le (query EnvShift [E;F]) D)) :
 branch shift_extension G V R (Succ B) U (Succ V) (query EnvShift [E;F]) (shifted Q D E F).
Proof.
 pose proof (push 4 V G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
 pose proof (push 4 V G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
 pose proof (push 4 V G _ HM) as PM;unfold raise in PM;rewrite ArithmeticHereditaryFacts.model_rename in PM.
 pose proof (push 4 V G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite syntax_limit_rename in PC.
 pose proof (push 4 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 4 V G _ HB) as PB;unfold raise,query in PB;cbn [rename_formula] in PB;rewrite invoke_rename in PB;cbn [map] in PB.
 unfold branch,raise;rewrite shifted_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C shift_extension R (Succ B) U (Succ V) (slot EnvShift) [binary GExtend (Var 0) (Var 1);binary GExtend (Var 2) (Var 3)] [E;F] 0 eq_refl (here _ _)) as HE;
 pose proof (argument C shift_extension R (Succ B) U (Succ V) (slot EnvShift) [binary GExtend (Var 0) (Var 1);binary GExtend (Var 2) (Var 3)] [E;F] 1 eq_refl (here _ _)) as HF;
 pose proof (recursive_premise C shift_extension R (Succ B) U (Succ V) (query EnvShift [E;F]) 0 (slot EnvShift) [Var 0;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HS;
 pose proof (external_premise C shift_extension R (Succ B) U (Succ V) (query EnvShift [E;F]) 0 Shift [Zero;Var 1;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HT;
 assert (HR:derives C (Le (query EnvShift [binary GExtend (Var 0) (Var 1);binary GExtend (Var 2) (Var 3)]) (up 4 D))) by
 (eapply query_equal;[exact HE|exact HF|relax PB]) end.
 eapply shift_equal;[exact HE|exact HF|].
 eapply ArithmeticHereditaryConstructors.shift_extension;[relax PM| | |exact HR].
 - eapply use_at;[eapply prior_value;[relax PP|eapply right_equality;[exact HE|apply first_bound]]|exact HS|].
   eapply transitive;[apply child_bound|exact HR].
 - eapply ArithmeticShiftHeadRecovery.recover;[relax PR|relax PT|relax PC|exact HT|eapply entry_bound;exact HR].
Defined.
Definition point_step G B R V U W T D Q E F
 (MR:derives G (model B R (Succ B))) (MS:derives G (ArithmeticHereditaryFacts.model V R (Succ B) U (Succ V)))
 (MT:derives G (model W T (Succ W))) (HM:derives G (ArithmeticHereditaryFacts.model D T (Succ W) Q (Succ D)))
 (HC:derives G (Le (syntax_limit D) W)) (HP:derives G (before (property V U D Q) E))
 (HS:derives G (shifted U V E F)) (HB:derives G (Le (query EnvShift [E;F]) D)) : derives G (shifted Q D E F).
Proof.
 eapply ArithmeticHereditaryFacts.cases;[|exact MS|exact HS].
 split;[exact (empty_branch G B R V U W T D Q E F HM HB)|].
 split;[exact (extension_branch G B R V U W T D Q E F MR MT HM HC HP HB)|exact tt].
Defined.
Definition at_step G B R V U W T D Q E
 (MR:derives G (model B R (Succ B))) (MS:derives G (ArithmeticHereditaryFacts.model V R (Succ B) U (Succ V)))
 (MT:derives G (model W T (Succ W))) (HM:derives G (ArithmeticHereditaryFacts.model D T (Succ W) Q (Succ D)))
 (HC:derives G (Le (syntax_limit D) W)) (HP:derives G (before (property V U D Q) E)) : derives G (at_code V U D Q E).
Proof.
 pose proof (push 1 V G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
 pose proof (push 1 V G _ MS) as PS;unfold raise in PS;rewrite ArithmeticHereditaryFacts.model_rename in PS.
 pose proof (push 1 V G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
 pose proof (push 1 V G _ HM) as PM;unfold raise in PM;rewrite ArithmeticHereditaryFacts.model_rename in PM.
 pose proof (push 1 V G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite syntax_limit_rename in PC.
 pose proof (push 1 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 2 apply imp_intro.
 eapply point_step;[relax PR|relax PS|relax PT|relax PM|relax PC|relax PP|apply under,here|apply here].
Defined.
Definition all_recover G B R V U W T D Q
 (MR:derives G (model B R (Succ B))) (MS:derives G (ArithmeticHereditaryFacts.model V R (Succ B) U (Succ V)))
 (MT:derives G (model W T (Succ W))) (HM:derives G (ArithmeticHereditaryFacts.model D T (Succ W) Q (Succ D)))
 (HC:derives G (Le (syntax_limit D) W)) : derives G (All (property V U D Q)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite model_rename in PR.
 pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite ArithmeticHereditaryFacts.model_rename in PS.
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite model_rename in PT.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite ArithmeticHereditaryFacts.model_rename in PM.
 pose proof (renaming _ _ Datatypes.S HC) as PC;cbn [rename_formula] in PC;rewrite syntax_limit_rename in PC.
 apply all_intro,imp_intro;eapply at_step;[relax PR|relax PS|relax PT|relax PM|relax PC|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property V U D Q)) end;apply here.
Defined.
Definition recover G B R V U W T D Q E F
 (MR:derives G (model B R (Succ B))) (MS:derives G (ArithmeticHereditaryFacts.model V R (Succ B) U (Succ V)))
 (MT:derives G (model W T (Succ W))) (HM:derives G (ArithmeticHereditaryFacts.model D T (Succ W) Q (Succ D)))
 (HC:derives G (Le (syntax_limit D) W))
 (HS:derives G (shifted U V E F)) (HB:derives G (Le (query EnvShift [E;F]) D)) : derives G (shifted Q D E F).
Proof.
 pose proof (all_elim G _ E (all_recover G B R V U W T D Q MR MS MT HM HC)) as H;rewrite property_inst in H.
 exact (use_at G V U D Q E F H HS HB).
Defined.
End ArithmeticEnvironmentShiftRecovery.
Print Assumptions ArithmeticEnvironmentShiftRecovery.all_recover.
Print Assumptions ArithmeticEnvironmentShiftRecovery.recover.
