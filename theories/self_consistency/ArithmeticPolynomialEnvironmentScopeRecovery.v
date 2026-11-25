(** Recover original EnvScope with a polynomial data-based syntax capacity. Every entry
    Scope is reconstructed in the fixed target checker; no source-to-target
    inclusion assumption or output scope premise is used. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticFactTransport ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticScopePolynomialRecovery.
Module ArithmeticPolynomialEnvironmentScopeRecovery.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.

Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticScopeClauseViews.ArithmeticScopeClauseViews ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.


Import StructuralCodes ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.

Definition scoped U V n l E:=ArithmeticHereditaryFacts.fact U (Succ V) EnvScope [n;l;E].
Definition syntax_limit D:=ArithmeticScopePolynomialRecovery.capacity (ArithmeticScopeCarrier.scope_limit D).
Lemma syntax_limit_rename D f : rename_term f (syntax_limit D)=syntax_limit (rename_term f D).
Proof. unfold syntax_limit;rewrite ArithmeticScopePolynomialRecovery.capacity_rename,ArithmeticScopeCarrier.scope_limit_rename;reflexivity. Qed.
Lemma syntax_limit_subst D f : subst_term f (syntax_limit D)=syntax_limit (subst_term f D).
Proof. unfold syntax_limit;rewrite ArithmeticScopePolynomialRecovery.capacity_subst,ArithmeticScopeCarrier.scope_limit_subst;reflexivity. Qed.
Definition point V U D Q E n l:=Imp (scoped U V n l E)
 (Imp (Le (query EnvScope [n;l;E]) D) (scoped Q D n l E)).
Definition at_code V U D Q E:=ArithmeticBoundedQuantifierBlocks.alls 2 V
 (point (up 2 V) (up 2 U) (up 2 D) (up 2 Q) (up 2 E) (Var 1) (Var 0)).
Definition property V U D Q:=at_code (shift_term V) (shift_term U) (shift_term D) (shift_term Q) (Var 0).
Lemma at_bounded V U D Q E : bounded (at_code V U D Q E).
Proof. apply alls_bounded,bounded_imp;[apply fact_bounded|apply bounded_imp;[constructor|apply fact_bounded]]. Qed.
Lemma scoped_rename U V n l E f : rename_formula f (scoped U V n l E)=scoped (rename_term f U) (rename_term f V) (rename_term f n) (rename_term f l) (rename_term f E).
Proof. unfold scoped,ArithmeticHereditaryFacts.fact;rewrite fact_rename;reflexivity. Qed.
Lemma point_rename V U D Q E n l f : rename_formula f (point V U D Q E n l)=point (rename_term f V) (rename_term f U) (rename_term f D) (rename_term f Q) (rename_term f E) (rename_term f n) (rename_term f l).
Proof. unfold point;cbn [rename_formula];rewrite !scoped_rename;unfold query;rewrite invoke_rename;reflexivity. Qed.
Lemma at_rename V U D Q E f : rename_formula f (at_code V U D Q E)=at_code (rename_term f V) (rename_term f U) (rename_term f D) (rename_term f Q) (rename_term f E).
Proof. unfold at_code;rewrite all_block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma scoped_subst U V n l E f : subst_formula f (scoped U V n l E)=scoped (subst_term f U) (subst_term f V) (subst_term f n) (subst_term f l) (subst_term f E).
Proof. unfold scoped,ArithmeticHereditaryFacts.fact;rewrite fact_subst;reflexivity. Qed.
Lemma point_subst V U D Q E n l f : subst_formula f (point V U D Q E n l)=point (subst_term f V) (subst_term f U) (subst_term f D) (subst_term f Q) (subst_term f E) (subst_term f n) (subst_term f l).
Proof. unfold point;cbn [subst_formula];rewrite !scoped_subst;unfold query;rewrite invoke_subst;reflexivity. Qed.
Lemma at_subst V U D Q E f : subst_formula f (at_code V U D Q E)=at_code (subst_term f V) (subst_term f U) (subst_term f D) (subst_term f Q) (subst_term f E).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst V U D Q E : inst E (property V U D Q)=at_code V U D Q E.
Proof. unfold property,inst;rewrite at_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename V U D Q f : rename_formula (lift_rename f) (property V U D Q)=property (rename_term f V) (rename_term f U) (rename_term f D) (rename_term f Q).
Proof. unfold property;rewrite at_rename,!rename_shift;reflexivity. Qed.
Lemma past_property V U D Q : past (property V U D Q)=before (property (shift_term V) (shift_term U) (shift_term D) (shift_term Q)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G V U D Q E n l (HP:derives G (at_code V U D Q E))
 (HF:derives G (scoped U V n l E)) (HB:derives G (Le (query EnvScope [n;l;E]) D)) : derives G (scoped Q D n l E).
Proof.
 pose (f:=fun z=>match z with 0=>l|_=>n end).
 assert (HN:forall z,z<2->derives G (Le (f z) V)).
 { intros [|[|z]] Hz;try lia;unfold f;apply reflects;
 [exact (field_bound G U (Succ V) (slot EnvScope) [n;l;E] 1 HF)|exact (field_bound G U (Succ V) (slot EnvScope) [n;l;E] 0 HF)]. }
 pose proof (assigned 2 G V _ f HN HP) as H;rewrite point_subst,!assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ H HF) HB).
Defined.
Definition prior_value G V U D Q E F (HP:derives G (before (property V U D Q) E))
 (HF:derives G (Le (Succ F) E)) : derives G (at_code V U D Q F).
Proof. pose proof (use_row G _ E F HP HF) as H;rewrite property_inst in H;exact H. Defined.
Definition query_equal G D n m l k E F (HN:derives G (Eq n m)) (HL:derives G (Eq l k)) (HE:derives G (Eq E F))
 (HB:derives G (Le (query EnvScope [m;k;F]) D)) : derives G (Le (query EnvScope [n;l;E]) D).
Proof. eapply left_equality;[apply symmetry;exact (ArithmeticFactTransport.call_equal G (slot EnvScope) [n;l;E] [m;k;F] (HN,(HL,(HE,tt))))|exact HB]. Defined.
Definition scope_equal G Q D n m l k E F (HN:derives G (Eq n m)) (HL:derives G (Eq l k)) (HE:derives G (Eq E F))
 (HS:derives G (scoped Q D n l E)) : derives G (scoped Q D m k F).
Proof. exact (ArithmeticFactTransport.transport G Q (Succ D) (slot EnvScope) [n;l;E] [m;k;F] (HN,(HL,(HE,tt))) HS). Defined.
Definition child_bound G n l E a : derives G (Le (query EnvScope [n;l;E]) (query EnvScope [n;Succ l;binary GExtend E a])).
Proof. apply pair_monotone;[apply reflexive|apply pair_monotone;[apply reflexive|apply pair_monotone;[apply successor_right,reflexive|apply pair_monotone;[apply forget_successor,first_bound|apply reflexive]]]]. Defined.
Definition empty_branch G B R V U W T D Q E n l
 (HM:derives G (ArithmeticHereditaryFacts.model D T (Succ W) Q (Succ D)))
 (HB:derives G (Le (query EnvScope [n;l;E]) D)) :
 branch ArithmeticHereditaryProgram.scope_empty G V R (Succ B) U (Succ V)
 (query EnvScope [n;l;E]) (scoped Q D n l E).
Proof.
 pose proof (push 1 V G _ HM) as PM;unfold raise in PM;rewrite ArithmeticHereditaryFacts.model_rename in PM.
 pose proof (push 1 V G _ HB) as PB;unfold raise,query in PB;cbn [rename_formula] in PB;rewrite invoke_rename in PB;cbn [map] in PB.
 unfold branch;change (derives (matrix ArithmeticHereditaryProgram.scope_empty R (Succ B) U (Succ V) (query EnvScope [n;l;E])::context 1 V G) (raise 1 (scoped Q D n l E))).
 unfold raise;rewrite scoped_rename.
 match goal with |-derives ?G _=>
 pose proof (argument G ArithmeticHereditaryProgram.scope_empty R (Succ B) U (Succ V) (slot EnvScope) [Var 0;Zero;atom GEmpty] [n;l;E] 0 eq_refl (here _ _)) as EN;
 pose proof (argument G ArithmeticHereditaryProgram.scope_empty R (Succ B) U (Succ V) (slot EnvScope) [Var 0;Zero;atom GEmpty] [n;l;E] 1 eq_refl (here _ _)) as EL;
 pose proof (argument G ArithmeticHereditaryProgram.scope_empty R (Succ B) U (Succ V) (slot EnvScope) [Var 0;Zero;atom GEmpty] [n;l;E] 2 eq_refl (here _ _)) as EE end.
 cbn [nth] in EN,EL,EE.
 eapply scope_equal;[exact EN|exact EL|exact EE|].
 eapply ArithmeticHereditaryConstructors.scope_empty;[relax PM|eapply query_equal;[exact EN|exact EL|exact EE|relax PB]].
Defined.
Definition extension_branch G B R V U W T D Q E n l
 (MR:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
 (HM:derives G (ArithmeticHereditaryFacts.model D T (Succ W) Q (Succ D)))
 (HC:derives G (Le (syntax_limit D) W))
 (HP:derives G (before (property V U D Q) E)) (HB:derives G (Le (query EnvScope [n;l;E]) D)) :
 branch ArithmeticHereditaryProgram.scope_extension G V R (Succ B) U (Succ V)
 (query EnvScope [n;l;E]) (scoped Q D n l E).
Proof.
 pose proof (push 4 V G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
 pose proof (push 4 V G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
 pose proof (push 4 V G _ HM) as PM;unfold raise in PM;rewrite ArithmeticHereditaryFacts.model_rename in PM.
 pose proof (push 4 V G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite syntax_limit_rename in PC.
 pose proof (push 4 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 4 V G _ HB) as PB;unfold raise,query in PB;cbn [rename_formula] in PB;rewrite invoke_rename in PB;cbn [map] in PB.
 unfold branch;change (derives (matrix ArithmeticHereditaryProgram.scope_extension R (Succ B) U (Succ V) (query EnvScope [n;l;E])::context 4 V G) (raise 4 (scoped Q D n l E))).
 unfold raise;rewrite scoped_rename.
 match goal with |-derives ?G _=>
 pose proof (argument G ArithmeticHereditaryProgram.scope_extension R (Succ B) U (Succ V) (slot EnvScope) [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)] [n;l;E] 0 eq_refl (here _ _)) as EN;
 pose proof (argument G ArithmeticHereditaryProgram.scope_extension R (Succ B) U (Succ V) (slot EnvScope) [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)] [n;l;E] 1 eq_refl (here _ _)) as EL;
 pose proof (argument G ArithmeticHereditaryProgram.scope_extension R (Succ B) U (Succ V) (slot EnvScope) [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)] [n;l;E] 2 eq_refl (here _ _)) as EE;
 pose proof (recursive_premise G ArithmeticHereditaryProgram.scope_extension R (Succ B) U (Succ V) (query EnvScope [n;l;E]) 0 (slot EnvScope) [Var 0;Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HS;
 pose proof (external_premise G ArithmeticHereditaryProgram.scope_extension R (Succ B) U (Succ V) (query EnvScope [n;l;E]) 0 Scope [Var 0;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HT end.
 cbn [nth] in EN,EL,EE.
 match goal with |-derives ?G _=>
 assert (HR:derives G (Le (query EnvScope [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)]) (up 4 D))) by
 (eapply query_equal;[exact EN|exact EL|exact EE|relax PB]) end.
 eapply scope_equal;[exact EN|exact EL|exact EE|].
 eapply ArithmeticHereditaryConstructors.scope_extension;[relax PM| | |exact HR].
 - eapply use_at;[eapply prior_value;[relax PP|eapply right_equality;[exact EE|apply first_bound]]|exact HS|].
   eapply transitive;[apply child_bound|exact HR].
 - eapply ArithmeticScopePolynomialRecovery.from_fields;[relax PR|relax PT|relax PC|exact HT| |].
   + eapply transitive;[exact (call_field _ (slot EnvScope) [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)] 0)|exact HR].
   + eapply transitive;[apply forget_successor,second_bound|].
     eapply transitive;[exact (call_field _ (slot EnvScope) [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)] 2)|exact HR].
Defined.
Definition point_step G B R V U W T D Q E n l
 (MR:derives G (model B R (Succ B))) (MS:derives G (ArithmeticHereditaryFacts.model V R (Succ B) U (Succ V)))
 (MT:derives G (model W T (Succ W))) (HM:derives G (ArithmeticHereditaryFacts.model D T (Succ W) Q (Succ D)))
 (HC:derives G (Le (syntax_limit D) W)) (HP:derives G (before (property V U D Q) E))
 (HS:derives G (scoped U V n l E)) (HB:derives G (Le (query EnvScope [n;l;E]) D)) : derives G (scoped Q D n l E).
Proof.
 eapply ArithmeticHereditaryFacts.cases;[|exact MS|exact HS].
 split;[exact (empty_branch G B R V U W T D Q E n l HM HB)|].
 split;[exact (extension_branch G B R V U W T D Q E n l MR MT HM HC HP HB)|exact tt].
Defined.
Definition at_step G B R V U W T D Q E
 (MR:derives G (model B R (Succ B))) (MS:derives G (ArithmeticHereditaryFacts.model V R (Succ B) U (Succ V)))
 (MT:derives G (model W T (Succ W))) (HM:derives G (ArithmeticHereditaryFacts.model D T (Succ W) Q (Succ D)))
 (HC:derives G (Le (syntax_limit D) W)) (HP:derives G (before (property V U D Q) E)) : derives G (at_code V U D Q E).
Proof.
 pose proof (push 2 V G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
 pose proof (push 2 V G _ MS) as PS;unfold raise in PS;rewrite ArithmeticHereditaryFacts.model_rename in PS.
 pose proof (push 2 V G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
 pose proof (push 2 V G _ HM) as PM;unfold raise in PM;rewrite ArithmeticHereditaryFacts.model_rename in PM.
 pose proof (push 2 V G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite syntax_limit_rename in PC.
 pose proof (push 2 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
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
 match goal with |-derives ?G _=>refine (eq_rect _ (fun A=>derives G A) _ _ (past_property V U D Q)) end;apply here.
Defined.
Definition recover G B R V U W T D Q E n l
 (MR:derives G (model B R (Succ B))) (MS:derives G (ArithmeticHereditaryFacts.model V R (Succ B) U (Succ V)))
 (MT:derives G (model W T (Succ W))) (HM:derives G (ArithmeticHereditaryFacts.model D T (Succ W) Q (Succ D)))
 (HC:derives G (Le (syntax_limit D) W))
 (HS:derives G (scoped U V n l E)) (HB:derives G (Le (query EnvScope [n;l;E]) D)) : derives G (scoped Q D n l E).
Proof.
 pose proof (all_elim G _ E (all_recover G B R V U W T D Q MR MS MT HM HC)) as H;rewrite property_inst in H.
 exact (use_at G V U D Q E n l H HS HB).
Defined.
End ArithmeticPolynomialEnvironmentScopeRecovery.
Print Assumptions ArithmeticPolynomialEnvironmentScopeRecovery.all_recover.
Print Assumptions ArithmeticPolynomialEnvironmentScopeRecovery.recover.
