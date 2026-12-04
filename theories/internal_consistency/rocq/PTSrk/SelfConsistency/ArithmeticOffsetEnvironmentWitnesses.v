(** Construct pointwise offset environments and their ORIGINAL scope facts
    in fixed carriers, retaining the source-dependent output envelope. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticPairEnvelope ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors ArithmeticEnvironmentShiftBounds ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftEnvelopes ArithmeticOffsetScope ArithmeticOffsetEnvironmentProgram ArithmeticOffsetEnvironmentConstructors ArithmeticOffsetEnvironmentBounds ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentSyntax ArithmeticOffsetEnvironmentConstruction ArithmeticOffsetShiftOutputSyntax ArithmeticOffsetShiftTotality ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticBinaryConstructors ArithmeticCallEnvelope.
Module ArithmeticOffsetEnvironmentWitnesses.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticOffsetEnvironmentSetup.ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentSyntax.ArithmeticOffsetEnvironmentSyntax.
Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Definition from_parent G P d n k E a F
 (HM:derives G (conditions P)) (HD:derives G (Le d (base_bound P)))
 (HN:derives G (Le n (source_bound P))) (HK:derives G (Le (Succ k) (source_bound P)))
 (HE:derives G (Le (binary GExtend E a) (source_bound P)))
 (HB:derives G (envelope (exponent P E) F)) (HP:derives G (mapped P d E F))
 (HC:derives G (scoped P (Add n d) k F))
 (HA:derives G (fact (base_table P) (Succ (base_bound P)) Scope [n;a])) :
 derives G (certificate P d n (Succ k) (binary GExtend E a)).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HD) as PD;cbn [rename_formula] in PD.
 pose proof (renaming _ _ Datatypes.S HN) as PN;cbn [rename_formula] in PN.
 pose proof (renaming _ _ Datatypes.S HK) as PK;cbn [rename_formula rename_term] in PK.
 pose proof (renaming _ _ Datatypes.S HE) as PE;cbn [rename_formula] in PE;rewrite binary_rename in PE.
 pose proof (renaming _ _ Datatypes.S HA) as PA;rewrite fact_rename in PA;cbn [map] in PA.
 pose proof (renaming _ _ Datatypes.S HB) as PB;rewrite envelope_rename,exponent_rename in PB.
 pose proof (renaming _ _ Datatypes.S HP) as PP;rewrite mapped_rename in PP.
 pose proof (renaming _ _ Datatypes.S HC) as PC;rewrite scoped_rename in PC;cbn [rename_term] in PC.
 pose proof (ArithmeticOffsetShiftTotality.shift_total G (base_bound P) (base_table P) (offset_bound P) (syntax_table P) (offset_table P) d n Zero a
  (base_model G P HM) (ArithmeticOffsetShiftCoherenceSetup.original_model G _ (coherence G P HM))
  (ArithmeticOffsetShiftCoherenceSetup.offset_model G _ (coherence G P HM)) (offset_cover G P HM) HD (zero G n) HA) as HV.
 eapply ex_elim;[exact HV|].
 unfold shift_formula;rewrite certificate_rename;cbn [rename_term];rewrite binary_rename.
 eapply ArithmeticOffsetEnvironmentConstruction.extension;
 [relax PM|relax PD|relax PN|relax PK|relax PE|relax PB|relax PP|relax PC|relax PA| |].
 - eapply and_left;eapply and_right;apply here.
 - eapply and_right;eapply and_right;apply here.
Defined.
Definition extension G P d n k E a
 (HM:derives G (conditions P)) (HD:derives G (Le d (base_bound P)))
 (HN:derives G (Le n (source_bound P))) (HK:derives G (Le (Succ k) (source_bound P)))
 (HE:derives G (Le (binary GExtend E a) (source_bound P)))
 (HP:derives G (certificate P d n k E))
 (HA:derives G (fact (base_table P) (Succ (base_bound P)) Scope [n;a])) :
 derives G (certificate P d n (Succ k) (binary GExtend E a)).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HD) as PD;cbn [rename_formula] in PD.
 pose proof (renaming _ _ Datatypes.S HN) as PN;cbn [rename_formula] in PN.
 pose proof (renaming _ _ Datatypes.S HK) as PK;cbn [rename_formula rename_term] in PK.
 pose proof (renaming _ _ Datatypes.S HE) as PE;cbn [rename_formula] in PE;rewrite binary_rename in PE.
 pose proof (renaming _ _ Datatypes.S HA) as PA;rewrite fact_rename in PA;cbn [map] in PA.
 eapply ex_elim;[exact HP|].
 unfold shift_formula;rewrite certificate_rename;cbn [rename_term];rewrite binary_rename.
 eapply from_parent;[relax PM|relax PD|relax PN|relax PK|relax PE| | | |relax PA].
 - eapply and_left;eapply and_right;apply here.
 - eapply and_left;eapply and_right;eapply and_right;apply here.
 - eapply and_right;eapply and_right;eapply and_right;apply here.
Defined.
End ArithmeticOffsetEnvironmentWitnesses.
Print Assumptions ArithmeticOffsetEnvironmentWitnesses.from_parent.
Print Assumptions ArithmeticOffsetEnvironmentWitnesses.extension.
