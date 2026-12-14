(** The original source models and twenty-four actual least-model
    certificates discharge every direct-offset typing guard at the chosen
    acyclic carriers. No typing or normalization success is assumed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticOffsetShiftProgram ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticStandardOffsetSetup ArithmeticHeadOffsetSetup ArithmeticWeakOffsetSetup ArithmeticOffsetSubstitutionSetup ArithmeticRawSubstitutionStatic ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetReadback ArithmeticOffsetNormalBridge ArithmeticOffsetLookupOperations ArithmeticOffsetContextSetup ArithmeticOffsetContextConstructors ArithmeticOffsetContextCoding ArithmeticOffsetContextSyntax ArithmeticTypingOffsetLimits ArithmeticOffsetReadbackBudget ArithmeticStandardOffsetSyntax ArithmeticTermTowerBounds.
Module ArithmeticTypingOffsetModelConditions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTypingOffsetLimits.ArithmeticTypingOffsetLimits.
Lemma readback_instance C R N d W F RZ RB NB H0 T0 RA NA RO TO RR RC TC RS RCS RK RP RU RV NV H1 T1 RY NY I :
 ArithmeticOffsetReadbackBudget.uniform (ArithmeticTypingOffsetParameters.standards
 (instance C R N d W F RZ RB NB H0 T0 RA NA RO TO RR RC TC RS RCS RK RP RU RV NV H1 T1 RY NY I))=readback C d W F.
Proof. unfold ArithmeticOffsetReadbackBudget.uniform,ArithmeticOffsetReadbackBudget.reserve,ArithmeticStandardOffsetSyntax.base,readback.
 apply f_equal;reflexivity. Qed.
Definition from_models G C R N d W F RZ RB NB H0 T0 RA NA RO TO RR RC TC RS RCS RK RP RU RV NV H1 T1 RY NY I
 (MR:derives G (ArithmeticCheckerFacts.model C R (Succ C)))
 (MN:derives G (ArithmeticNormalizedFacts.model C R (Succ C) N (Succ C)))
 (MRZ:derives G (ArithmeticCheckerFacts.model (scope C d W F) RZ (Succ (scope C d W F))))
 (MRB:derives G (ArithmeticCheckerFacts.model (standard_source C d W F) RB (Succ (standard_source C d W F))))
 (MNB:derives G (ArithmeticNormalizedFacts.model (standard_source C d W F) RB (Succ (standard_source C d W F)) NB (Succ (standard_source C d W F))))
 (MH0:derives G (ArithmeticHeadPathProgram.model (old_path C d W F) NB (Succ (standard_source C d W F)) H0))
 (MT0:derives G (ArithmeticStandardProgram.model (old_path C d W F) H0 (Succ (old_path C d W F)) T0))
 (MRA:derives G (ArithmeticCheckerFacts.model (input C d W F) RA (Succ (input C d W F))))
 (MNA:derives G (ArithmeticNormalizedFacts.model (input C d W F) RA (Succ (input C d W F)) NA (Succ (input C d W F))))
 (MRO:derives G (ArithmeticCheckerFacts.model (offset C d W F) RO (Succ (offset C d W F))))
 (MTO:derives G (ArithmeticOffsetShiftProgram.model (offset C d W F) RO (Succ (offset C d W F)) TO (Succ (offset C d W F))))
 (MRR:derives G (ArithmeticCheckerFacts.model (raw C d W F) RR (Succ (raw C d W F))))
 (MRC:derives G (ArithmeticCheckerFacts.model (compact_offset C d W F) RC (Succ (compact_offset C d W F))))
 (MTC:derives G (ArithmeticOffsetShiftProgram.model (compact_offset C d W F) RC (Succ (compact_offset C d W F)) TC (Succ (compact_offset C d W F))))
 (MRS:derives G (ArithmeticCheckerFacts.model (compact_shift C d W F) RS (Succ (compact_shift C d W F))))
 (MRCS:derives G (ArithmeticCheckerFacts.model (compact_scope C d W F) RCS (Succ (compact_scope C d W F))))
 (MRK:derives G (ArithmeticCheckerFacts.model (compact C d W F) RK (Succ (compact C d W F))))
 (MRP:derives G (ArithmeticCheckerFacts.model (substitution_scope C d W F) RP (Succ (substitution_scope C d W F))))
 (MRU:derives G (ArithmeticCheckerFacts.model (substitution_shift C d W F) RU (Succ (substitution_shift C d W F))))
 (MRV:derives G (ArithmeticCheckerFacts.model (substitution_target C d W F) RV (Succ (substitution_target C d W F))))
 (MNV:derives G (ArithmeticNormalizedFacts.model (weak_aux C d W F) RV (Succ (substitution_target C d W F)) NV (Succ (weak_aux C d W F))))
 (MH1:derives G (ArithmeticHeadPathProgram.model (new_path C d W F) NV (Succ (weak_aux C d W F)) H1))
 (MT1:derives G (ArithmeticStandardProgram.model (new_path C d W F) H1 (Succ (new_path C d W F)) T1))
 (MRY:derives G (ArithmeticCheckerFacts.model (output C d W F) RY (Succ (output C d W F))))
 (MNY:derives G (ArithmeticNormalizedFacts.model (output_aux C d W F) RY (Succ (output C d W F)) NY (Succ (output_aux C d W F))))
 (MI:derives G (ArithmeticOffsetContextSyntax.model (ArithmeticTypingOffsetParameters.contexts (instance C R N d W F RZ RB NB H0 T0 RA NA RO TO RR RC TC RS RCS RK RP RU RV NV H1 T1 RY NY Zero)) I (Succ (context C d W F))))
 : derives G (ArithmeticTypingOffsetSetup.conditions (instance C R N d W F RZ RB NB H0 T0 RA NA RO TO RR RC TC RS RCS RK RP RU RV NV H1 T1 RY NY I)).
Proof.
 assert (HS:derives G (ArithmeticOffsetSubstitutionSetup.conditions
  (substitution_instance C d W F RA RO TO RR RC TC RS RCS RK RP RU RV))).
 { unfold ArithmeticOffsetSubstitutionSetup.conditions.
   apply and_intro;[exact MRA|].
   apply and_intro.
   - unfold ArithmeticOffsetShiftCoherenceSetup.conditions.
     apply and_intro;[exact MRO|apply and_intro;[exact MTO|apply and_intro;[exact MRR|apply raw_cover_0]]].
   - apply and_intro;[apply reflexive|apply and_intro;[apply raw_cover_1|]].
     apply and_intro.
     + unfold ArithmeticRawSubstitutionStatic.static.
       apply and_intro;[exact MRR|].
       apply and_intro.
       * unfold ArithmeticOffsetShiftCoherenceSetup.conditions.
         apply and_intro;[exact MRC|apply and_intro;[exact MTC|apply and_intro;[exact MRS|apply reflexive]]].
       * apply and_intro;[apply reflexive|apply and_intro;[exact MRCS|]].
         apply and_intro;[apply compact_scope_cover_0|apply and_intro;[apply compact_scope_cover_1|]].
         apply and_intro;[exact MRK|apply and_intro;[apply compact_cover_0|apply and_intro;[apply compact_cover_1|apply eq_reflexivity]]].
     + apply and_intro;[exact MRP|apply and_intro;[exact MRU|apply and_intro;[exact MRV|]]].
       apply and_intro;[apply reflexive|apply and_intro;[apply reflexive|apply substitution_target_cover_0]]. }
 assert (HT:derives G (ArithmeticStandardOffsetSetup.conditions
  (standard_instance C d W F RB NB H0 T0 RA NA RO TO RR RC TC RS RCS RK RP RU RV NV H1 T1))).
 { unfold ArithmeticStandardOffsetSetup.conditions,ArithmeticStandardOffsetSetup.insertion_conditions_f.
   apply and_intro.
   - unfold ArithmeticHeadOffsetSetup.conditions.
     apply and_intro.
     + unfold ArithmeticWeakOffsetSetup.conditions.
       apply and_intro;[exact HS|apply and_intro;[exact MNA|apply and_intro;[exact MNV|apply weak_aux_cover_0]]].
     + apply and_intro;[exact MRB|apply and_intro;[exact MNB|apply input_cover_0]].
   - apply and_intro;[exact MH0|apply and_intro;[exact MT0|apply and_intro;[exact MH1|apply and_intro;[exact MT1|]]]].
     apply and_intro;[apply reflexive|apply and_intro;[apply reflexive|]].
     apply and_intro;[apply input_cover_1|apply and_intro;[apply input_cover_2|apply eq_reflexivity]]. }
 unfold ArithmeticTypingOffsetSetup.conditions.
 apply and_intro;[exact HT|].
 apply and_intro.
 - unfold ArithmeticOffsetReadback.preconditions,ArithmeticOffsetNormalBridge.capacities.
   apply and_intro;[apply and_intro;[apply substitution_target_cover_1|apply weak_aux_cover_1]|].
   apply and_intro;apply reflexive.
 - apply and_intro;[exact MR|apply and_intro;[exact MN|apply and_intro;[exact MI|]]].
   apply and_intro.
   + unfold ArithmeticOffsetContextSetup.conditions,ArithmeticOffsetContextSetup.lookup_setup,ArithmeticOffsetLookupOperations.ready.
     apply and_intro.
     * apply and_intro;[exact HS|apply and_intro;[exact MRZ|apply and_intro;[exact MRY|]]].
       apply and_intro;[apply input_cover_3|apply output_cover_6].
     * apply and_intro;[apply input_cover_4|apply output_cover_3].
   + apply and_intro;[apply context_cover_1|].
     apply and_intro;[apply and_intro;[apply output_cover_4|apply output_cover_5]|].
     apply and_intro;[exact MNY|].
     apply and_intro;[apply scope_cover_0|].
     apply and_intro;[apply scope_cover_1|].
     apply and_intro;[apply standard_source_cover_0|].
     apply and_intro;[apply standard_source_cover_1|].
     apply and_intro;[apply context_cover_0|].
     apply and_intro;[apply output_cover_0|].
     apply and_intro;[apply output_cover_1|].
     apply and_intro;[apply output_aux_cover_0|].
     apply and_intro;[rewrite readback_instance;apply output_cover_2|].
     apply and_intro;[rewrite readback_instance;apply output_aux_cover_1|].
     apply and_intro;[apply output_aux_cover_2|].
     apply and_intro;[apply output_aux_cover_3|].
     apply and_intro;[apply output_aux_cover_4|apply eq_reflexivity].
Defined.
End ArithmeticTypingOffsetModelConditions.
Print Assumptions ArithmeticTypingOffsetModelConditions.from_models.
