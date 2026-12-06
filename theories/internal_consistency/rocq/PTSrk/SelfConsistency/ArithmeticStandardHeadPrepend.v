(** An arbitrary original counted head prefix composes with Standard in fixed tables. Bounded EA induction proves the exact additive count, retaining explicit numeric capacities and no reduction-totality hypothesis. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStandardHeadPrependSyntax ArithmeticStandardHeadPrependCore ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticStandardBounds.
Module ArithmeticStandardHeadPrepend.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStandardHeadPrependSyntax.ArithmeticStandardHeadPrependSyntax.

Definition point_step G N T V H W S h n t z j u
 (MH:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H))
 (MS:derives G (ArithmeticStandardProgram.model W H (Succ V) S))
 (CV:derives G (Le (ArithmeticStandardBounds.limit N) V))
 (CW:derives G (Le (ArithmeticStandardBounds.limit N) W))
 (HP:derives G (before (property N V H W S) h))
 (BC:derives G (Le (Add h j) N)) (BU:derives G (Le u N))
 (HH:derives G (ArithmeticHeadPathProgram.fact V H n t h z))
 (HS:derives G (ArithmeticStandardProgram.fact W S n z j u)) : derives G (ArithmeticStandardProgram.fact W S n t (Add h j) u).
Proof.
 eapply ArithmeticHeadPathProgram.cases;[|exact MH|exact HH].
 split;[exact (ArithmeticStandardHeadPrependCore.identity_branch G N T V H W S h n t z j u HS)|].
 split;[exact (ArithmeticStandardHeadPrependCore.step_branch G N T V H W S h n t z j u MH MS CV CW HP BC BU HS)|exact tt].
Defined.
Definition at_step G N T V H W S h
 (MH:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H))
 (MS:derives G (ArithmeticStandardProgram.model W H (Succ V) S))
 (CV:derives G (Le (ArithmeticStandardBounds.limit N) V))
 (CW:derives G (Le (ArithmeticStandardBounds.limit N) W))
 (HP:derives G (before (property N V H W S) h)) : derives G (at_code N V H W S h).
Proof.
 pose proof (push 5 (Add V W) G _ MH) as PMH;unfold raise in PMH;cbn [rename_formula] in PMH;rewrite ArithmeticHeadPathProgram.model_rename in PMH;cbn [rename_term] in PMH.
 pose proof (push 5 (Add V W) G _ MS) as PMS;unfold raise in PMS;cbn [rename_formula] in PMS;rewrite ArithmeticStandardProgram.model_rename in PMS;cbn [rename_term] in PMS.
 pose proof (push 5 (Add V W) G _ CV) as PCV;unfold raise in PCV;cbn [rename_formula] in PCV;rewrite ArithmeticStandardBounds.limit_rename in PCV;cbn [rename_term] in PCV.
 pose proof (push 5 (Add V W) G _ CW) as PCW;unfold raise in PCW;cbn [rename_formula] in PCW;rewrite ArithmeticStandardBounds.limit_rename in PCW;cbn [rename_term] in PCW.
 pose proof (push 5 (Add V W) G _ HP) as PHP;unfold raise in PHP;cbn [rename_formula] in PHP;rewrite before_rename,property_rename in PHP;cbn [rename_term] in PHP.

 apply ArithmeticBoundedQuantifierBlocks.introduce;do 4 apply imp_intro.
 eapply point_step;[relax PMH|relax PMS|relax PCV|relax PCW|relax PHP|apply under,under,under,here|apply under,under,here|apply under,here|apply here].
Defined.
Definition all_prefixes G N T V H W S
 (MH:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H))
 (MS:derives G (ArithmeticStandardProgram.model W H (Succ V) S))
 (CV:derives G (Le (ArithmeticStandardBounds.limit N) V))
 (CW:derives G (Le (ArithmeticStandardBounds.limit N) W)) : derives G (All (property N V H W S)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S MH) as PMH;cbn [rename_formula] in PMH;rewrite ArithmeticHeadPathProgram.model_rename in PMH;cbn [rename_term] in PMH.
 pose proof (renaming _ _ Datatypes.S MS) as PMS;cbn [rename_formula] in PMS;rewrite ArithmeticStandardProgram.model_rename in PMS;cbn [rename_term] in PMS.
 pose proof (renaming _ _ Datatypes.S CV) as PCV;cbn [rename_formula] in PCV;rewrite ArithmeticStandardBounds.limit_rename in PCV;cbn [rename_term] in PCV.
 pose proof (renaming _ _ Datatypes.S CW) as PCW;cbn [rename_formula] in PCW;rewrite ArithmeticStandardBounds.limit_rename in PCW;cbn [rename_term] in PCW.

 apply all_intro,imp_intro;eapply at_step;[apply under;exact PMH|apply under;exact PMS|apply under;exact PCV|apply under;exact PCW|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property N V H W S)) end;apply here.
Defined.
Definition prepend G N T V H W S h n t z j u
 (MH:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H))
 (MS:derives G (ArithmeticStandardProgram.model W H (Succ V) S))
 (CV:derives G (Le (ArithmeticStandardBounds.limit N) V))
 (CW:derives G (Le (ArithmeticStandardBounds.limit N) W))
 (BC:derives G (Le (Add h j) N)) (BU:derives G (Le u N))
 (HH:derives G (ArithmeticHeadPathProgram.fact V H n t h z))
 (HS:derives G (ArithmeticStandardProgram.fact W S n z j u)) : derives G (ArithmeticStandardProgram.fact W S n t (Add h j) u).
Proof.
 pose proof (all_elim G _ h (all_prefixes G N T V H W S MH MS CV CW)) as D;rewrite property_inst in D.
 exact (use_at G N V H W S h n t z j u D BC BU HH HS).
Defined.

End ArithmeticStandardHeadPrepend.
