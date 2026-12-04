(** Initial and subsequent binder lifts preserve the source-depth state.
    They use the existing iteration constructor, not a new relation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticDomainDeductions ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticCheckerFacts ArithmeticHereditaryProgram
 ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentSyntax ArithmeticIteratedEnvironmentZero
 ArithmeticIteratedEnvironmentNext ArithmeticLiftedEnvironmentSyntax ArithmeticSourceDepthState.
Module ArithmeticSourceDepthLift.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticPairEnvelope.ArithmeticPairEnvelope
 ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup
 ArithmeticIteratedEnvironmentSyntax.ArithmeticIteratedEnvironmentSyntax ArithmeticSourceDepthState.ArithmeticSourceDepthState.
Definition point P e k F Y:=And (envshift P F Y) (state P e k (ArithmeticLiftedEnvironmentSyntax.lifted Y)).
Definition certificate P e k F:=BEx (target_bound P)
 (point (rename_parameters S P) (shift_term e) (shift_term k) (shift_term F) (Var 0)).
Lemma point_bounded P e k F Y : bounded (point P e k F Y).
Proof. apply bounded_and;[apply ArithmeticCheckerFacts.fact_bounded|apply state_bounded]. Qed.
Lemma certificate_bounded P e k F : bounded (certificate P e k F).
Proof. apply bounded_ex,point_bounded. Qed.
Lemma point_rename P e k F Y f : rename_formula f (point P e k F Y)=point
 (rename_parameters f P) (rename_term f e) (rename_term f k) (rename_term f F) (rename_term f Y).
Proof. unfold point;cbn [rename_formula];rewrite envshift_rename,state_rename,ArithmeticLiftedEnvironmentSyntax.lifted_rename;reflexivity. Qed.
Lemma point_subst P e k F Y f : subst_formula f (point P e k F Y)=point
 (subst_parameters f P) (subst_term f e) (subst_term f k) (subst_term f F) (subst_term f Y).
Proof. unfold point;cbn [subst_formula];rewrite envshift_subst,state_subst,ArithmeticLiftedEnvironmentSyntax.lifted_subst;reflexivity. Qed.
Lemma certificate_rename P e k F f : rename_formula f (certificate P e k F)=certificate
 (rename_parameters f P) (rename_term f e) (rename_term f k) (rename_term f F).
Proof. unfold certificate,BEx;cbn [rename_formula];rewrite point_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Lemma certificate_subst P e k F f : subst_formula f (certificate P e k F)=certificate
 (subst_parameters f P) (subst_term f e) (subst_term f k) (subst_term f F).
Proof. unfold certificate,BEx;cbn [subst_formula];rewrite point_subst,parameters_lift,!lift_shift;reflexivity. Qed.
Definition introduce G P e k F Y (HY:derives G (envshift P F Y))
 (SY:derives G (state P e k (ArithmeticLiftedEnvironmentSyntax.lifted Y))) : derives G (certificate P e k F).
Proof.
 apply (ex_intro _ _ Y);cbn [inst subst_formula subst_term replace_zero];rewrite point_subst,parameters_inst;
 cbn [subst_term replace_zero];rewrite !instantiate_shift_term;apply and_intro.
 - apply reflects;exact (ArithmeticCheckerFacts.field_bound G (target_table P) (Succ (target_bound P))
   (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvShift) [F;Y] 1 HY).
 - apply and_intro;assumption.
Defined.
Definition from_next G P e j F d h l E
 (BD:derives G (Le (Succ d) (base_bound P))) (DJ:derives G (Le (Succ d) (Succ j)))
 (HE:derives G (envelope e E)) (SE:derives G (source_scoped P h l E))
 (HN:derives G (ArithmeticIteratedEnvironmentNext.next P d h l E F)) : derives G (certificate P e j F).
Proof.
 pose proof (renaming _ _ S BD) as PB;cbn [rename_formula rename_term] in PB.
 pose proof (renaming _ _ S DJ) as PJ;cbn [rename_formula rename_term] in PJ.
 pose proof (renaming _ _ S HE) as PE;rewrite envelope_rename in PE.
 pose proof (renaming _ _ S SE) as PS;rewrite source_scoped_rename in PS.
 eapply ex_elim;[exact HN|];unfold shift_formula;rewrite certificate_rename.
 eapply introduce;[eapply and_left;do 2 eapply and_right;apply here|].
 eapply (ArithmeticSourceDepthState.introduce _ (rename_parameters S P) (shift_term e) (shift_term j)
  (ArithmeticLiftedEnvironmentSyntax.lifted (Var 0)) (Succ (shift_term d)) (shift_term h) (shift_term l) (shift_term E));
 [relax PB|relax PJ|relax PE|relax PS|eapply and_left;eapply and_right;apply here].
Defined.
Definition point_construct G P e k F d h l E (MP:derives G (conditions P))
 (HP:derives G (ArithmeticSourceDepthState.point P e k F d h l E))
 (CK:derives G (Le (Succ (Succ k)) (base_bound P))) : derives G (certificate P e (Succ k) F).
Proof.
 assert (DK:derives G (Le (Succ d) (Succ (Succ k)))) by
  (apply successor_monotone;eapply and_left;eapply and_right;exact HP).
 assert (BD:derives G (Le (Succ d) (base_bound P))) by (eapply transitive;[exact DK|exact CK]).
 eapply from_next;[exact BD|exact DK|eapply and_left;do 2 eapply and_right;exact HP|
 eapply and_left;do 3 eapply and_right;exact HP|].
 eapply ArithmeticIteratedEnvironmentNext.construct_next;
 [exact MP|exact BD|eapply and_left;do 3 eapply and_right;exact HP|do 4 eapply and_right;exact HP].
Defined.
Definition construct G P e k F (MP:derives G (conditions P)) (HS:derives G (state P e k F))
 (CK:derives G (Le (Succ (Succ k)) (base_bound P))) : derives G (certificate P e (Succ k) F).
Proof.
 pose proof (push 4 (witness_bound P) G _ MP) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 4 (witness_bound P) G _ CK) as PC;unfold raise in PC;cbn [rename_formula rename_term] in PC.
 unfold state in HS;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HS].
 unfold raise;rewrite certificate_rename;cbn [rename_term].
 eapply point_construct;[relax PM|apply here|relax PC].
Defined.
Definition first G P e k n l E (MP:derives G (conditions P))
 (SE:derives G (source_scoped P n l E)) (HE:derives G (envelope e E))
 (CB:derives G (Le (Succ Zero) (base_bound P))) : derives G (certificate P e k E).
Proof.
 eapply (from_next G P e k E Zero n l E);[exact CB|apply successor_monotone,zero|exact HE|exact SE|].
 exact (ArithmeticIteratedEnvironmentNext.construct_next G P Zero n l E E MP CB SE
  (ArithmeticIteratedEnvironmentZero.zero_fact G P n l E MP SE)).
Defined.
End ArithmeticSourceDepthLift.
Print Assumptions ArithmeticSourceDepthLift.construct.
Print Assumptions ArithmeticSourceDepthLift.first.
