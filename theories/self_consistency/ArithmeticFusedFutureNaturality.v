(** Two observations of the same hereditary call in adjacent target worlds
    shift their selected output. The worker grade is arbitrary. The maps of
    the common substitution are genuine finite offset-environment facts. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryFacts ArithmeticHereditaryProgram ArithmeticHereditaryCarrier ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturality
 ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapSeed ArithmeticHereditaryFunctionSetup ArithmeticHereditaryFunctionality ArithmeticModelCarrier
 ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentSyntax ArithmeticOffsetEnvironmentCoherenceSyntax ArithmeticOffsetEnvironmentCoherence ArithmeticOffsetEnvironmentBridge
 ArithmeticOffsetEnvironmentZero ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftExtension ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels ArithmeticTypingOffsetOrigin ArithmeticFixedOriginOperations ArithmeticFactTransport.
Module ArithmeticFusedFutureNaturality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation hs:=ArithmeticHereditaryNaturalitySetup.syntax_bound.
Local Abbreviation hw:=ArithmeticHereditaryNaturalitySetup.worker_bound.
Local Abbreviation hr:=ArithmeticHereditaryNaturalitySetup.syntax_table.
Local Abbreviation ht:=ArithmeticHereditaryNaturalitySetup.worker_table.
Local Abbreviation es:=ArithmeticOffsetEnvironmentSetup.completion_bound.
Local Abbreviation ew:=ArithmeticOffsetEnvironmentSetup.target_bound.
Local Abbreviation er:=ArithmeticOffsetEnvironmentSetup.completion_table.
Local Abbreviation et:=ArithmeticOffsetEnvironmentSetup.target_table.
Local Abbreviation emap:=ArithmeticOffsetEnvironmentSyntax.mapped.
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation sc:=ArithmeticTypingOffsetOrigin.type_scope.
Local Abbreviation raw:=ArithmeticTypingOffsetOrigin.shifted.
Local Abbreviation bp:=ArithmeticTypingOffsetParameters.substitutions.
Definition run K r n E t y:=ArithmeticHereditaryFacts.fact (ht K) (Succ (hw K)) ArithmeticHereditaryProgram.Replace [r;n;E;t;y].
Definition aligned K L P:=And (ArithmeticHereditaryNaturalitySetup.conditions K) (And (ArithmeticOffsetEnvironmentSetup.conditions L)
 (And (ArithmeticOffsetEnvironmentCoherenceSyntax.cover L) (And (ArithmeticTypingOffsetSetup.conditions P)
 (And (Le (es L) (hs K)) (And (Le (ew L) (hw K)) (Le (ArithmeticHereditaryNaturalitySetup.completion_bound K) (ArithmeticOffsetSubstitutionSetup.raw_source_bound (bp P)))))))).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition adjacent G K L P r n d E F H t y z (M:derives G (aligned K L P)) (F0:derives G (emap L d E F)) (F1:derives G (emap L (Succ d) E H))
 (Y:derives G (run K r (Add n d) F t y)) (Z:derives G (run K r (Add n (Succ d)) H t z)):derives G (raw P Zero y z).
Proof.
 assert (MK:derives G (ArithmeticHereditaryNaturalitySetup.conditions K)) by (get M).
 assert (ML:derives G (ArithmeticOffsetEnvironmentSetup.conditions L)) by (get M).
 assert (MP:derives G (ArithmeticTypingOffsetSetup.conditions P)) by (get M).
 pose proof (ArithmeticHereditaryNaturalitySetup.map_conditions _ K MK) as HC.
 pose proof (ArithmeticOffsetEnvironmentCoherence.adjacent G L E d F H ML ltac:(get M) F0 F1) as SH.
 assert (HF:derives G (ArithmeticHereditaryNaturalitySetup.mapped K Zero F H)).
 { eapply ArithmeticEnvironmentMapSeed.from_shift;[exact HC|].
   eapply (ArithmeticHereditaryCarrier.two_model_fact G (ew L) (hw K) (es L) (hs K) (er L) (hr K) (et L) (ht K) ArithmeticHereditaryProgram.EnvShift [F;H]);
   [get M|get M|exact (ArithmeticOffsetShiftCoherenceSetup.completion_model _ _ (ArithmeticOffsetEnvironmentSetup.coherence _ _ ML))|
   exact (ArithmeticEnvironmentMapSetup.original_model _ _ HC)|exact (ArithmeticOffsetEnvironmentSetup.target_model _ _ ML)|exact (ArithmeticHereditaryNaturalitySetup.worker_model _ _ MK)|exact SH]. }
 assert (Z':derives G (run K r (Succ (Add n d)) H t z)).
 { eapply ArithmeticFactTransport.transport;[|exact Z]. split;[apply eq_reflexivity|split;[apply arithmetic,addition_successor|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]]. }
 pose proof (ArithmeticHereditaryNaturality.mapped_replace G K r (Add n d) F t y Zero H z MK (zero _ _) HF Y Z') as R.
 eapply ArithmeticModelCarrier.original_fact;[get M|exact (ArithmeticHereditaryNaturalitySetup.completion_model _ K MK)|
 exact (ArithmeticOffsetSubstitutionSetup.raw_source_model _ _ (ArithmeticTypingOffsetModels.substitution_conditions _ P MP))|exact R].
Defined.
Definition step G K L P r n d E F H t s y z (M:derives G (aligned K L P)) (F0:derives G (emap L d E F)) (F1:derives G (emap L (Succ d) E H))
 (Y:derives G (run K r (Add n d) F t y)) (Z:derives G (run K r (Add n (Succ d)) H t z)) (HS:derives G (sc P n s))
 (B:derives G (Le (Succ d) (ArithmeticOffsetSubstitutionSetup.source_bound (bp P)))) (O:derives G (off P Zero d s y)):
 derives G (off P Zero (Succ d) s z).
Proof. eapply ArithmeticOffsetShiftExtension.advance;[exact (ArithmeticTypingOffsetModels.substitution_conditions _ P ltac:(get M))|exact B|apply zero|exact HS|exact O|eapply adjacent;[exact M|exact F0|exact F1|exact Y|exact Z]]. Defined.
Definition initial G K L P r n E F t s y (M:derives G (aligned K L P)) (F0:derives G (emap L Zero E F)) (S:derives G (run K r n E t s))
 (Y:derives G (run K r (Add n Zero) F t y)) (HS:derives G (sc P n s)):derives G (off P Zero Zero s y).
Proof.
 pose proof (ArithmeticOffsetEnvironmentZero.zero_identity _ L E F ltac:(get M) F0) as EF.
 assert (Y':derives G (run K r n E t y)).
 { eapply ArithmeticFactTransport.transport;[|exact Y];split;[apply eq_reflexivity|split;[apply arithmetic,addition_zero|split;[exact EF|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]]. }
 pose (C:=ArithmeticHereditaryFunctionSetup.HereditaryFunctionParameters (hs K) (hw K) (hr K) (ht K)).
 assert (MK:derives G (ArithmeticHereditaryNaturalitySetup.conditions K)) by (get M).
 assert (eq:derives G (Eq s y)) by (eapply (ArithmeticHereditaryFunctionality.replace_unique _ C r n E t);
 [apply and_intro;[exact (ArithmeticEnvironmentMapSetup.original_model _ _ (ArithmeticHereditaryNaturalitySetup.map_conditions _ _ MK))|exact (ArithmeticHereditaryNaturalitySetup.worker_model _ _ MK)]|exact S|exact Y']).
 eapply ArithmeticFactTransport.transport;[|exact (ArithmeticFixedOriginOperations.zero_offset _ P n s ltac:(get M) HS)].
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact eq|exact tt]]]].
Defined.
End ArithmeticFusedFutureNaturality.
Print Assumptions ArithmeticFusedFutureNaturality.initial.
Print Assumptions ArithmeticFusedFutureNaturality.step.
