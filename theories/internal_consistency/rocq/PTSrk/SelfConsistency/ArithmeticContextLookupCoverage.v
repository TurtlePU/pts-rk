(** Source lookup existence is a bounded formula and is constructed from
    original Context. It remains true when the genuine model is enlarged. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticWitnessAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftCoherenceSyntax ArithmeticOffsetShiftEnvelopes ArithmeticSerializationBounds ArithmeticModelCarrier ArithmeticContextLookupModelSyntax ArithmeticContextLookupComplete.
Module ArithmeticContextLookupCoverage.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticOffsetShiftCoherenceSetup.ArithmeticOffsetShiftCoherenceSetup.
Import ArithmeticContextLookupComplete.ArithmeticContextLookupComplete.

Definition point B T n C i:=Imp (Le (Succ i) n) (certificate B B T C i).
Definition total B T n C:=BAll n (point (shift_term B) (shift_term T) (shift_term n) (shift_term C) (Var 0)).
Lemma point_bounded B T n C i : bounded (point B T n C i).
Proof. apply bounded_imp;[constructor|apply certificate_bounded]. Qed.
Lemma total_bounded B T n C : bounded (total B T n C).
Proof. apply bounded_all,point_bounded. Qed.
Lemma point_rename B T n C i f : rename_formula f (point B T n C i)=
 point (rename_term f B) (rename_term f T) (rename_term f n) (rename_term f C) (rename_term f i).
Proof. unfold point;cbn [rename_formula rename_term];rewrite certificate_rename;reflexivity. Qed.
Lemma total_rename B T n C f : rename_formula f (total B T n C)=
 total (rename_term f B) (rename_term f T) (rename_term f n) (rename_term f C).
Proof. unfold total,BAll;cbn [rename_formula rename_term];rewrite point_rename,!rename_shift;reflexivity. Qed.
Lemma point_subst B T n C i f : subst_formula f (point B T n C i)=
 point (subst_term f B) (subst_term f T) (subst_term f n) (subst_term f C) (subst_term f i).
Proof. unfold point;cbn [subst_formula subst_term];rewrite certificate_subst;reflexivity. Qed.
Lemma total_subst B T n C f : subst_formula f (total B T n C)=
 total (subst_term f B) (subst_term f T) (subst_term f n) (subst_term f C).
Proof. unfold total,BAll;cbn [subst_formula subst_term];rewrite point_subst,!lift_shift;reflexivity. Qed.
Definition use G B T n C i (HT:derives G (total B T n C)) (HI:derives G (Le (Succ i) n)) :
 derives G (certificate B B T C i).
Proof.
 pose proof (all_elim G _ i HT) as H;cbn [inst subst_formula subst_term replace_zero] in H;
 rewrite point_subst in H;cbn [subst_term replace_zero] in H;rewrite !instantiate_shift_term in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ H (forget_successor G i n HI)) HI).
Defined.
Definition certificate_transfer G V B R W T C i
 (MR:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
 (CB:derives G (Le B W)) (HC:derives G (certificate V B R C i)) : derives G (certificate W W T C i).
Proof.
 pose proof (renaming _ _ S MR) as PR;rewrite model_rename in PR.
 pose proof (renaming _ _ S MT) as PT;rewrite model_rename in PT.
 pose proof (renaming _ _ S CB) as PC;cbn [rename_formula] in PC.
 eapply ex_elim;[exact HC|].
 unfold shift_formula;rewrite certificate_rename.
 eapply (introduce _ _ _ _ _ _ (Var 0)).
 - eapply transitive;[apply reflects;exact (field_bound _ (shift_term R) (Succ (shift_term B)) Lookup [shift_term C;shift_term i;Var 0] 2 (and_right _ _ _ (here _ _)))|relax PC].
 - eapply ArithmeticModelCarrier.original_fact;[relax PC|relax PR|relax PT|eapply and_right;apply here].
Defined.
Definition transfer G B R W T n C
 (MR:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
 (CB:derives G (Le B W)) (HC:derives G (total B R n C)) : derives G (total W T n C).
Proof.
 pose proof (renaming _ _ S MR) as PR;rewrite model_rename in PR.
 pose proof (renaming _ _ S MT) as PT;rewrite model_rename in PT.
 pose proof (renaming _ _ S CB) as PC;cbn [rename_formula] in PC.
 pose proof (renaming _ _ S HC) as PH;rewrite total_rename in PH.
 apply all_intro,imp_intro,imp_intro.
 eapply certificate_transfer;[relax PR|relax PT|relax PC|eapply use;[relax PH|apply here]].
Defined.
Definition from_context G B R W T n C
 (MR:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
 (CW:derives G (Le (ArithmeticContextLookupModelSyntax.completion_limit B) W))
 (HC:derives G (fact R (Succ B) Context [n;C])) : derives G (total W T n C).
Proof.
 pose proof (renaming _ _ S MR) as PR;rewrite model_rename in PR.
 pose proof (renaming _ _ S MT) as PT;rewrite model_rename in PT.
 pose proof (renaming _ _ S CW) as PC;cbn [rename_formula] in PC;rewrite ArithmeticContextLookupModelSyntax.completion_limit_rename in PC.
 pose proof (renaming _ _ S HC) as PH;rewrite fact_rename in PH;cbn [map rename_term] in PH.
 apply all_intro,imp_intro,imp_intro.
 eapply certificate_transfer;[relax PT|relax PT|apply reflexive|].
 eapply complete;[relax PR|relax PT|relax PC|relax PH|apply here].
Defined.
End ArithmeticContextLookupCoverage.
Print Assumptions ArithmeticContextLookupCoverage.transfer.
Print Assumptions ArithmeticContextLookupCoverage.from_context.
