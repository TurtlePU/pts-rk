(** Construct successive direct-offset witnesses and their ORIGINAL Shift.
    The source declaration stays fixed; offset growth is bounded by its context. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticWitnessAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftCoherenceSyntax ArithmeticOffsetShiftEnvelopes ArithmeticSerializationBounds ArithmeticFactTransport ArithmeticOffsetShiftOutputSyntax ArithmeticOffsetShiftTotality ArithmeticOffsetShiftZero ArithmeticOffsetShiftCoherence ArithmeticContextLookupTotalSyntax.
Module ArithmeticContextLookupOffset.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticOffsetShiftCoherenceSetup.ArithmeticOffsetShiftCoherenceSetup.
Import ArithmeticContextLookupTotalSyntax.ArithmeticContextLookupTotalSyntax.

Definition point P d a u v:=And (renamed P Zero (Succ d) a v) (shifted P Zero u v).
Definition result P d a u:=BEx (offset_bound P)
 (point (rename_parameters S P) (shift_term d) (shift_term a) (shift_term u) (Var 0)).
Lemma point_subst P d a u v f : subst_formula f (point P d a u v)=
 point (subst_parameters f P) (subst_term f d) (subst_term f a) (subst_term f u) (subst_term f v).
Proof. unfold point;cbn [subst_formula];rewrite renamed_subst,shifted_subst;reflexivity. Qed.
Lemma point_rename P d a u v f : rename_formula f (point P d a u v)=
 point (rename_parameters f P) (rename_term f d) (rename_term f a) (rename_term f u) (rename_term f v).
Proof. unfold point;cbn [rename_formula];rewrite renamed_rename,shifted_rename;reflexivity. Qed.
Lemma result_rename P d a u f : rename_formula f (result P d a u)=
 result (rename_parameters f P) (rename_term f d) (rename_term f a) (rename_term f u).
Proof. unfold result,BEx;cbn [rename_formula rename_term];rewrite point_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Lemma result_bounded P d a u : bounded (result P d a u).
Proof. apply bounded_ex;unfold point,renamed,shifted;apply bounded_and;apply fact_bounded. Qed.
Definition introduce G P d a u v (HO:derives G (renamed P Zero (Succ d) a v)) (HS:derives G (shifted P Zero u v)) :
 derives G (result P d a u).
Proof.
 apply (ex_intro _ _ v);cbn [inst subst_formula subst_term replace_zero];rewrite point_subst,parameters_inst;
 cbn [subst_term replace_zero];rewrite !instantiate_shift_term.
 apply and_intro;[exact (ArithmeticOffsetShiftCoherenceSyntax.renamed_field G P Zero (Succ d) a v 3 HO)|apply and_intro;assumption].
Defined.
Definition initial G P B R m a (HM:derives G (conditions P)) (MR:derives G (model B R (Succ B)))
 (HC:derives G (covers P B)) (HF:derives G (fact R (Succ B) Scope [m;a])) : derives G (renamed P Zero Zero a a).
Proof.
 pose proof (renaming _ _ S HM) as PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (renaming _ _ S HF) as PHF;rewrite fact_rename in PHF;cbn [map rename_term] in PHF.
 eapply ex_elim;[exact (ArithmeticOffsetShiftTotality.shift_total G B R (offset_bound P) (syntax_table P) (offset_table P)
 Zero m Zero a MR (original_model G P HM) (offset_model G P HM) (and_left _ _ _ HC) (zero G B) (zero G m) HF)|].
 unfold shift_formula;rewrite renamed_rename;cbn [rename_term].
 match goal with |-derives ?C _=>assert (HO:derives C (renamed (rename_parameters S P) Zero Zero (shift_term a) (Var 0)))
 by (eapply and_right;eapply and_right;apply here) end.
 eapply ArithmeticFactTransport.transport;[|exact HO].
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[|exact tt]]]].
 exact (ArithmeticOffsetShiftZero.zero_identity _ _ Zero _ _ (under _ _ _ PHM) HO).
Defined.
Definition next G P B R m d a u (HM:derives G (conditions P)) (MR:derives G (model B R (Succ B)))
 (HC:derives G (covers P B)) (HD:derives G (Le (Succ d) B))
 (HF:derives G (fact R (Succ B) Scope [m;a])) (HU:derives G (renamed P Zero d a u)) : derives G (result P d a u).
Proof.
 pose proof (renaming _ _ S HM) as PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (renaming _ _ S HU) as PHU;rewrite renamed_rename in PHU;cbn [map rename_term] in PHU.
 eapply ex_elim;[exact (ArithmeticOffsetShiftTotality.shift_total G B R (offset_bound P) (syntax_table P) (offset_table P)
 (Succ d) m Zero a MR (original_model G P HM) (offset_model G P HM) (and_left _ _ _ HC) HD (zero G m) HF)|].
 unfold shift_formula;rewrite result_rename.
 match goal with |-derives ?C _=>assert (HO:derives C (renamed (rename_parameters S P) Zero (Succ (shift_term d)) (shift_term a) (Var 0)))
 by (eapply and_right;eapply and_right;apply here) end.
 eapply introduce;[exact HO|eapply ArithmeticOffsetShiftCoherence.adjacent;[relax PHM|relax PHU|exact HO]].
Defined.
End ArithmeticContextLookupOffset.
Print Assumptions ArithmeticContextLookupOffset.initial.
Print Assumptions ArithmeticContextLookupOffset.next.
