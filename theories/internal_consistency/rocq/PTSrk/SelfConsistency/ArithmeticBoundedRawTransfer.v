(** Transfer constructed raw replacement and its Scope into fixed models,
    retaining the source data bound on the output. The destination carriers
    never become input data bounds for later resource initialization. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticStructuralCallBounds ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticEnvironmentScopeRecovery ArithmeticScopeModelRecovery ArithmeticScopeCarrier ArithmeticOriginalModelExistence ArithmeticIteratedEnvironmentBounds ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentSyntax ArithmeticIteratedEnvironmentModels ArithmeticIteratedEnvironmentModelSyntax ArithmeticRawReplacementTotalModelSyntax ArithmeticConstructedRawReplacement ArithmeticHornModelSubstitution ArithmeticIteratedEnvironmentModelActions.
From PTSrk.SelfConsistency Require Import ArithmeticUniformRawReplacement ArithmeticRawReplacementProgram ArithmeticRawReplacementCarrier ArithmeticModelCarrier ArithmeticRawReplacementTotalSyntax ArithmeticRawReplacementTotalSetup.
From PTSrk.SelfConsistency Require Import ArithmeticDigitSubstitution.
Module ArithmeticBoundedRawTransfer.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCallBounds.ArithmeticCallBounds ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds.


Import ArithmeticUniformRawReplacement.ArithmeticUniformRawReplacement ArithmeticDigitSubstitution.ArithmeticDigitSubstitution.

Definition certificate A W R V T n E t:=BEx (size A)
 (And (ArithmeticRawReplacementProgram.fact (shift_term T) (Succ (shift_term V)) ArithmeticRawReplacementProgram.Replace [shift_term n;shift_term E;shift_term t;Var 0])
 (fact (shift_term R) (Succ (shift_term W)) Scope [shift_term n;Var 0])).
Lemma certificate_rename A W R V T n E t f : rename_formula f (certificate A W R V T n E t)=certificate
 (rename_term f A) (rename_term f W) (rename_term f R) (rename_term f V) (rename_term f T) (rename_term f n) (rename_term f E) (rename_term f t).
Proof. unfold certificate,BEx;cbn [rename_formula];rewrite ArithmeticRawReplacementProgram.fact_rename,fact_rename,!rename_shift,size_rename;cbn [map rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Lemma certificate_subst A W R V T n E t f : subst_formula f (certificate A W R V T n E t)=certificate
 (subst_term f A) (subst_term f W) (subst_term f R) (subst_term f V) (subst_term f T) (subst_term f n) (subst_term f E) (subst_term f t).
Proof. unfold certificate,BEx;cbn [subst_formula];rewrite ArithmeticRawReplacementProgram.fact_subst,fact_subst,!lift_shift,size_subst;cbn [map subst_term lift_subst];rewrite !lift_shift;reflexivity. Qed.
Definition introduce G A W R V T n E t u
 (BA:derives G (Le u (size A)))
 (HU:derives G (ArithmeticRawReplacementProgram.fact T (Succ V) ArithmeticRawReplacementProgram.Replace [n;E;t;u]))
 (HS:derives G (fact R (Succ W) Scope [n;u])) : derives G (certificate A W R V T n E t).
Proof.
 apply (ex_intro _ _ u);cbn [inst subst_formula].
 rewrite ArithmeticRawReplacementProgram.fact_subst,fact_subst,!instantiate_shift_term.
 cbn [map subst_term replace_zero];rewrite !instantiate_shift_term.
 apply and_intro;[exact BA|apply and_intro;assumption].
Defined.
Definition transfer G A S Q W R V T n E t u
 (MS:derives G (model (size A) S (Succ (size A))))
 (MQ:derives G (ArithmeticRawReplacementProgram.model (size A) S (Succ (size A)) Q (Succ (size A))))
 (MR:derives G (model W R (Succ W)))
 (MT:derives G (ArithmeticRawReplacementProgram.model V R (Succ W) T (Succ V)))
 (HW:derives G (Le (size A) W)) (HV:derives G (Le (size A) V))
 (HU:derives G (ArithmeticRawReplacementProgram.fact Q (Succ (size A)) ArithmeticRawReplacementProgram.Replace [n;E;t;u]))
 (HS:derives G (fact S (Succ (size A)) Scope [n;u])) : derives G (certificate A W R V T n E t).
Proof.
 eapply introduce.
 - apply reflects;exact (field_bound G Q (Succ (size A)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [n;E;t;u] 3 HU).
 - exact (ArithmeticRawReplacementCarrier.two_model_fact G (size A) V (size A) W S R Q T ArithmeticRawReplacementProgram.Replace [n;E;t;u] HV HW MS MR MQ MT HU).
 - exact (ArithmeticModelCarrier.original_fact G (size A) W S R Scope [n;u] HW MS MR HS).
Defined.
Definition from_point G A S Q W R V T n k E t
 (HP:derives G (ArithmeticConstructedRawReplacement.point (dummy A) n k E t S Q))
 (MR:derives G (model W R (Succ W)))
 (MT:derives G (ArithmeticRawReplacementProgram.model V R (Succ W) T (Succ V)))
 (HW:derives G (Le (size A) W)) (HV:derives G (Le (size A) V)) : derives G (certificate A W R V T n E t).
Proof.
 pose proof (and_left _ _ _ HP) as MS.
 pose proof (and_left _ _ _ (and_right _ _ _ HP)) as MQ.
 pose proof (and_right _ _ _ (and_right _ _ _ HP)) as HC.
 change (derives G (model (size A) S (Succ (size A)))) in MS.
 change (derives G (ArithmeticRawReplacementProgram.model (size A) S (Succ (size A)) Q (Succ (size A)))) in MQ.
 pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite model_rename in PS;cbn [rename_term] in PS;rewrite size_rename in PS.
 pose proof (renaming _ _ Datatypes.S MQ) as PQ;rewrite ArithmeticRawReplacementProgram.model_rename in PQ;cbn [rename_term] in PQ;rewrite !size_rename in PQ.
 pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite model_rename in PR.
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite ArithmeticRawReplacementProgram.model_rename in PT.
 pose proof (renaming _ _ Datatypes.S HW) as PW;cbn [rename_formula] in PW;rewrite size_rename in PW.
 pose proof (renaming _ _ Datatypes.S HV) as PV;cbn [rename_formula] in PV;rewrite size_rename in PV.
 eapply ex_elim;[exact HC|].
 unfold shift_formula;rewrite certificate_rename.
 match goal with |-derives (?F::?C) _=>
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (here C F)))) as HU;
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (here C F)))) as HS end.
 unfold ArithmeticRawReplacementTotalSyntax.output in HU;rewrite <- ArithmeticRawReplacementTotalSetup.bound_rename in HU.
 unfold ArithmeticRawReplacementTotalSyntax.scoped in HS;rewrite <- ArithmeticRawReplacementTotalSetup.bound_rename in HS.
 match type of HU with derives ?G _=>
 change (derives G (ArithmeticRawReplacementProgram.fact (shift_term Q) (Succ (rename_term Datatypes.S (size A))) ArithmeticRawReplacementProgram.Replace [shift_term n;shift_term E;shift_term t;Var 0])) in HU;
 change (derives G (fact (shift_term S) (Succ (rename_term Datatypes.S (size A))) Scope [shift_term n;Var 0])) in HS end.
 rewrite size_rename in HU,HS.
 eapply (transfer _ (shift_term A));[relax PS|relax PQ|relax PR|relax PT|relax PW|relax PV|exact HU|exact HS].
Defined.
Definition from_package G A W R V T n k E t
 (HP:derives G (package A n k E t))
 (MR:derives G (model W R (Succ W)))
 (MT:derives G (ArithmeticRawReplacementProgram.model V R (Succ W) T (Succ V)))
 (HW:derives G (Le (size A) W)) (HV:derives G (Le (size A) V)) : derives G (certificate A W R V T n E t).
Proof.
 pose proof (push 2 (storage A) G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
 pose proof (push 2 (storage A) G _ MT) as PT;unfold raise in PT;rewrite ArithmeticRawReplacementProgram.model_rename in PT.
 pose proof (push 2 (storage A) G _ HW) as PW;unfold raise in PW;cbn [rename_formula] in PW;rewrite size_rename in PW.
 pose proof (push 2 (storage A) G _ HV) as PV;unfold raise in PV;cbn [rename_formula] in PV;rewrite size_rename in PV.
 unfold package,ArithmeticConstructedRawReplacement.package in HP.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HP].
 unfold raise;rewrite certificate_rename.
 eapply from_point;[|relax PR|relax PT|relax PW|relax PV].
 unfold dummy,ArithmeticIteratedEnvironmentSetup.up_parameters in *.
 rewrite basis_rename in *;apply here.
Defined.
Definition total G B S Z Q A W R V T n k E t
 (HI:derives G (inputs B S Z Q A n k E t))
 (MR:derives G (model W R (Succ W)))
 (MT:derives G (ArithmeticRawReplacementProgram.model V R (Succ W) T (Succ V)))
 (HW:derives G (Le (size A) W)) (HV:derives G (Le (size A) V)) : derives G (certificate A W R V T n E t).
Proof. eapply from_package;[exact (construct G B S Z Q A n k E t HI)|exact MR|exact MT|exact HW|exact HV]. Defined.
End ArithmeticBoundedRawTransfer.
Print Assumptions ArithmeticBoundedRawTransfer.total.
