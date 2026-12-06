(** Construct all eight auxiliary models inside EA for scoped Normal-or-Step selection. The public universal deduction assumes only an original finite model and a literal Scope fact; three output certificates and source scope are retained. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticConstructedNormalChoiceSyntax ArithmeticNormalChoiceBounds ArithmeticNormalChoiceModels ArithmeticNormalChoice ArithmeticModelTelescope ArithmeticNormalStepProgram ArithmeticFiniteSetActions ArithmeticRawSubstitutionModelSyntax.
Module ArithmeticConstructedNormalChoice.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticModelTelescope.ArithmeticModelTelescope ArithmeticNormalChoiceBounds.ArithmeticNormalChoiceBounds ArithmeticNormalChoiceModels.ArithmeticNormalChoiceModels ArithmeticConstructedNormalChoiceSyntax.ArithmeticConstructedNormalChoiceSyntax.
Definition finish G B R A O H K D U N Q n t (HM:derives G (models B R A O H K D U N Q)) (HS:derives G (fact R (Succ B) Scope [n;t])) (BU:derives G (Le U (storage B))) (BN:derives G (Le N (storage B))) (BQ:derives G (Le Q (storage B))) : derives G (package B n t).
Proof.
 eapply introduce;[exact BU|exact BN|exact BQ|];unfold point.
 apply and_intro;[exact (output_original G B R A O H K D U N Q HM)|apply and_intro;[exact (normal G B R A O H K D U N Q HM)|apply and_intro;[exact (step G B R A O H K D U N Q HM)|apply and_intro;[exact (export_output G B R A O H K D U N Q Scope [n;t] HM HS)|exact (ArithmeticNormalChoice.select G B R A O H K D U N Q n t HM HS)]]]].
Defined.
Definition with_normal G B R A O H K D U N n t
 (MR:derives G (certificate (Original B) R))
 (HS:derives G (fact R (Succ B) Scope [n;t]))
 (MA:derives G (certificate (Original (offsets B)) A))
 (MO:derives G (certificate (Offset (offsets B) A) O))
 (MH:derives G (certificate (Original (ArithmeticRawSubstitutionModelSyntax.shifts B)) H))
 (MK:derives G (certificate (Original (ArithmeticRawSubstitutionModelSyntax.scopes B)) K))
 (MD:derives G (certificate (Original (target B)) D))
 (MU:derives G (certificate (Original (syntax B)) U))
 (MN:derives G (certificate (Normalized (limit B) U (syntax B)) N))
 (BU:derives G (Le U (storage B)))
 (BN:derives G (Le N (storage B))) : derives G (package B n t).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite certificate_rename in PMR;repeat progress (cbn [rename_term map map_request] in PMR;rewrite ?offsets_rename,?target_rename,?syntax_rename,?limit_rename,?ArithmeticRawSubstitutionModelSyntax.shifts_rename,?ArithmeticRawSubstitutionModelSyntax.scopes_rename in PMR).
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite fact_rename in PHS;repeat progress (cbn [rename_term map map_request] in PHS;rewrite ?offsets_rename,?target_rename,?syntax_rename,?limit_rename,?ArithmeticRawSubstitutionModelSyntax.shifts_rename,?ArithmeticRawSubstitutionModelSyntax.scopes_rename in PHS).
 pose proof (renaming _ _ Datatypes.S MA) as PMA;rewrite certificate_rename in PMA;repeat progress (cbn [rename_term map map_request] in PMA;rewrite ?offsets_rename,?target_rename,?syntax_rename,?limit_rename,?ArithmeticRawSubstitutionModelSyntax.shifts_rename,?ArithmeticRawSubstitutionModelSyntax.scopes_rename in PMA).
 pose proof (renaming _ _ Datatypes.S MO) as PMO;rewrite certificate_rename in PMO;repeat progress (cbn [rename_term map map_request] in PMO;rewrite ?offsets_rename,?target_rename,?syntax_rename,?limit_rename,?ArithmeticRawSubstitutionModelSyntax.shifts_rename,?ArithmeticRawSubstitutionModelSyntax.scopes_rename in PMO).
 pose proof (renaming _ _ Datatypes.S MH) as PMH;rewrite certificate_rename in PMH;repeat progress (cbn [rename_term map map_request] in PMH;rewrite ?offsets_rename,?target_rename,?syntax_rename,?limit_rename,?ArithmeticRawSubstitutionModelSyntax.shifts_rename,?ArithmeticRawSubstitutionModelSyntax.scopes_rename in PMH).
 pose proof (renaming _ _ Datatypes.S MK) as PMK;rewrite certificate_rename in PMK;repeat progress (cbn [rename_term map map_request] in PMK;rewrite ?offsets_rename,?target_rename,?syntax_rename,?limit_rename,?ArithmeticRawSubstitutionModelSyntax.shifts_rename,?ArithmeticRawSubstitutionModelSyntax.scopes_rename in PMK).
 pose proof (renaming _ _ Datatypes.S MD) as PMD;rewrite certificate_rename in PMD;repeat progress (cbn [rename_term map map_request] in PMD;rewrite ?offsets_rename,?target_rename,?syntax_rename,?limit_rename,?ArithmeticRawSubstitutionModelSyntax.shifts_rename,?ArithmeticRawSubstitutionModelSyntax.scopes_rename in PMD).
 pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite certificate_rename in PMU;repeat progress (cbn [rename_term map map_request] in PMU;rewrite ?offsets_rename,?target_rename,?syntax_rename,?limit_rename,?ArithmeticRawSubstitutionModelSyntax.shifts_rename,?ArithmeticRawSubstitutionModelSyntax.scopes_rename in PMU).
 pose proof (renaming _ _ Datatypes.S MN) as PMN;rewrite certificate_rename in PMN;repeat progress (cbn [rename_term map map_request] in PMN;rewrite ?offsets_rename,?target_rename,?syntax_rename,?limit_rename,?ArithmeticRawSubstitutionModelSyntax.shifts_rename,?ArithmeticRawSubstitutionModelSyntax.scopes_rename in PMN).
 pose proof (renaming _ _ Datatypes.S BU) as PBU;cbn [rename_formula] in PBU;rewrite storage_rename in PBU;repeat progress (cbn [rename_term map map_request] in PBU;rewrite ?offsets_rename,?target_rename,?syntax_rename,?limit_rename,?ArithmeticRawSubstitutionModelSyntax.shifts_rename,?ArithmeticRawSubstitutionModelSyntax.scopes_rename in PBU).
 pose proof (renaming _ _ Datatypes.S BN) as PBN;cbn [rename_formula] in PBN;rewrite storage_rename in PBN;repeat progress (cbn [rename_term map map_request] in PBN;rewrite ?offsets_rename,?target_rename,?syntax_rename,?limit_rename,?ArithmeticRawSubstitutionModelSyntax.shifts_rename,?ArithmeticRawSubstitutionModelSyntax.scopes_rename in PBN).
 pose proof (ArithmeticNormalStepProgram.exists_model G (limit B) N (Succ (limit B))) as EX.
 unfold shift_term in EX;rewrite limit_rename in EX;cbn [rename_term] in EX;rewrite ?limit_rename in EX.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite package_rename.
 eapply (finish _ (shift_term B) (shift_term R) (shift_term A) (shift_term O) (shift_term H) (shift_term K) (shift_term D) (shift_term U) (shift_term N) (Var 0) (shift_term n) (shift_term t));[|apply under;exact PHS|apply under;exact PBU|apply under;exact PBN|].
 - unfold models.
   apply and_intro;[apply under;exact PMR|].
   apply and_intro;[apply under;exact PMA|].
   apply and_intro;[apply under;exact PMO|].
   apply and_intro;[apply under;exact PMH|].
   apply and_intro;[apply under;exact PMK|].
   apply and_intro;[apply under;exact PMD|].
   apply and_intro;[apply under;exact PMU|].
   apply and_intro;[apply under;exact PMN|].
   eapply and_right;apply here.
 - match goal with |-derives (?F::?GG) _=>pose proof (and_left _ _ _ (here GG F)) as HZ end.
   assert (EC:shift_term (ArithmeticFiniteSetActions.capacity (Succ (limit B)))=ArithmeticFiniteSetActions.capacity (Succ (limit (shift_term B)))) by (unfold ArithmeticFiniteSetActions.capacity,shift_term;cbn [rename_term];rewrite limit_rename;reflexivity).
   match type of HZ with derives ?C _=>pose proof (eq_rect _ (fun b=>derives C (Le (Var 0) b)) HZ _ EC) as HZ2 end.
   eapply transitive;[exact HZ2|apply extend_left].
Defined.
Definition requests B:=[Original (offsets (up 0 B));Offset (offsets (up 1 B)) (Var 0);Original (ArithmeticRawSubstitutionModelSyntax.shifts (up 2 B));Original (ArithmeticRawSubstitutionModelSyntax.scopes (up 3 B));Original (target (up 4 B));Original (syntax (up 5 B));Normalized (limit (up 6 B)) (Var 0) (syntax (up 6 B))].
Lemma certificates_ready B : ArithmeticModelTelescope.certificates (requests B)=And (And (Le (Var 6) (ArithmeticFiniteSetActions.capacity (Succ (offsets (up 7 B))))) (certificate (Original (offsets (up 7 B))) (Var 6))) (And (And (Le (Var 5) (ArithmeticFiniteSetActions.capacity (Succ (offsets (up 7 B))))) (certificate (Offset (offsets (up 7 B)) (Var 6)) (Var 5))) (And (And (Le (Var 4) (ArithmeticFiniteSetActions.capacity (Succ (ArithmeticRawSubstitutionModelSyntax.shifts (up 7 B))))) (certificate (Original (ArithmeticRawSubstitutionModelSyntax.shifts (up 7 B))) (Var 4))) (And (And (Le (Var 3) (ArithmeticFiniteSetActions.capacity (Succ (ArithmeticRawSubstitutionModelSyntax.scopes (up 7 B))))) (certificate (Original (ArithmeticRawSubstitutionModelSyntax.scopes (up 7 B))) (Var 3))) (And (And (Le (Var 2) (ArithmeticFiniteSetActions.capacity (Succ (target (up 7 B))))) (certificate (Original (target (up 7 B))) (Var 2))) (And (And (Le (Var 1) (ArithmeticFiniteSetActions.capacity (Succ (syntax (up 7 B))))) (certificate (Original (syntax (up 7 B))) (Var 1))) (And (And (Le (Var 0) (ArithmeticFiniteSetActions.capacity (Succ (limit (up 7 B))))) (certificate (Normalized (limit (up 7 B)) (Var 1) (syntax (up 7 B))) (Var 0))) (Eq Zero Zero))))))).
Proof.
 unfold requests,ArithmeticModelTelescope.certificates;cbn [length];unfold raise;cbn [rename_formula];rewrite !certificate_rename.
 cbn [map_request rename_term];unfold shift_term,up;rewrite !rename_term_comp.
 repeat progress (rewrite ?ArithmeticModelTelescope.storage_rename,?offsets_rename,?target_rename,?syntax_rename,?limit_rename,?ArithmeticRawSubstitutionModelSyntax.shifts_rename,?ArithmeticRawSubstitutionModelSyntax.scopes_rename;cbn [map_request rename_term];rewrite ?rename_term_comp).
 reflexivity. Qed.
Definition construct G B R n t (MR:derives G (certificate (Original B) R)) (HS:derives G (fact R (Succ B) Scope [n;t])) : derives G (package B n t).
Proof.
 pose proof (ArithmeticModelTelescope.push (requests B) G _ MR) as PMR;unfold raise in PMR;rewrite certificate_rename in PMR;cbn [requests length map_request rename_term] in PMR.
 pose proof (ArithmeticModelTelescope.push (requests B) G _ HS) as PHS;unfold raise in PHS;rewrite fact_rename in PHS;cbn [requests length map rename_term] in PHS.
 eapply (ArithmeticModelTelescope.use_certificates G (requests B));unfold raise;rewrite package_rename;cbn [requests length].
 match goal with |-derives ?C _=>pose proof (eq_rect _ (fun F=>derives C F) (here (ArithmeticModelTelescope.context (requests B) G) (ArithmeticModelTelescope.certificates (requests B))) _ (certificates_ready B)) as HM end.
 pose proof (and_left _ _ _ HM) as MA.
 pose proof (and_right _ _ _ HM) as TAIL1.
 pose proof (and_left _ _ _ TAIL1) as MO.
 pose proof (and_right _ _ _ TAIL1) as TAIL2.
 pose proof (and_left _ _ _ TAIL2) as MH.
 pose proof (and_right _ _ _ TAIL2) as TAIL3.
 pose proof (and_left _ _ _ TAIL3) as MK.
 pose proof (and_right _ _ _ TAIL3) as TAIL4.
 pose proof (and_left _ _ _ TAIL4) as MD.
 pose proof (and_right _ _ _ TAIL4) as TAIL5.
 pose proof (and_left _ _ _ TAIL5) as MU.
 pose proof (and_right _ _ _ TAIL5) as TAIL6.
 pose proof (and_left _ _ _ TAIL6) as MN.
 eapply (with_normal _ (up 7 B) (up 7 R) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0) (up 7 n) (up 7 t)).
 - apply under;exact PMR.
 - apply under;exact PHS.
 - eapply and_right;exact MA.
 - eapply and_right;exact MO.
 - eapply and_right;exact MH.
 - eapply and_right;exact MK.
 - eapply and_right;exact MD.
 - eapply and_right;exact MU.
 - eapply and_right;exact MN.
 - eapply transitive;[eapply and_left;exact MU|apply extend_right].
 - eapply transitive;[eapply and_left;exact MN|apply extend_left].
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 4 (Imp (certificate (Original (Var 3)) (Var 2)) (Imp (fact (Var 2) (Succ (Var 3)) Scope [Var 1;Var 0]) (package (Var 3) (Var 1) (Var 0)))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 4 apply all_intro;do 2 apply imp_intro;eapply (construct _ (Var 3) (Var 2) (Var 1) (Var 0));[apply under,here|apply here]. Defined.

End ArithmeticConstructedNormalChoice.
