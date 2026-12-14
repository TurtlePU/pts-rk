(** All model and numerical premises of constructive transport are supplied
    at the fixed acyclic carriers; no operation totality is used here. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup ArithmeticHereditaryNaturalitySetup ArithmeticEnvironmentAlignmentSetup ArithmeticEnvironmentMapSetup ArithmeticMappedLookupConstruction ArithmeticIdentityAlignmentSyntax ArithmeticIteratedEnvironmentModelConditions ArithmeticBoundedWorkerSetup ArithmeticBoundedWorkerLimits ArithmeticCheckerFacts ArithmeticHereditaryFacts ArithmeticVariableEnvironmentProgram ArithmeticOffsetShiftProgram ArithmeticOffsetEnvironmentProgram ArithmeticEnvironmentMapProgram ArithmeticPairEnvelope.
Module ArithmeticBoundedWorkerModelConditions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticBoundedWorkerLimits.ArithmeticBoundedWorkerLimits.
Definition from_models G Q L R0 R1 T1 A O S U M F V I R2 T2 S2 M2 U2 V2
 (HQ:derives G (ArithmeticHereditaryNormalSetup.conditions Q))
 (HL:derives G (ArithmeticPairEnvelope.envelope L (source_size Q)))
 (MR0:derives G (ArithmeticCheckerFacts.model (scope_limit Q) R0 (Succ (scope_limit Q))))
 (MR1:derives G (ArithmeticCheckerFacts.model (lift_base Q L) R1 (Succ (lift_base Q L))))
 (MT1:derives G (ArithmeticHereditaryFacts.model (data_worker Q L) (R1) (Succ (lift_base Q L)) T1 (Succ (data_worker Q L))))
 (MA:derives G (ArithmeticCheckerFacts.model (lift_offset Q L) A (Succ (lift_offset Q L))))
 (MO:derives G (ArithmeticOffsetShiftProgram.model (lift_offset Q L) (A) (Succ (lift_offset Q L)) O (Succ (lift_offset Q L))))
 (MS:derives G (ArithmeticCheckerFacts.model (lift_completion Q L) S (Succ (lift_completion Q L))))
 (MU:derives G (ArithmeticHereditaryFacts.model (lift_completion Q L) (S) (Succ (lift_completion Q L)) U (Succ (lift_completion Q L))))
 (MM:derives G (ArithmeticOffsetEnvironmentProgram.model (lift_map Q L) (O) (Succ (lift_offset Q L)) M (Succ (lift_map Q L))))
 (MF:derives G (ArithmeticOffsetEnvironmentProgram.model (lift_append Q L) (Zero) (Zero) F (Succ (lift_append Q L))))
 (MV:derives G (ArithmeticHereditaryFacts.model (lift_target Q L) (S) (Succ (lift_completion Q L)) V (Succ (lift_target Q L))))
 (MI:derives G (ArithmeticVariableEnvironmentProgram.model (lift_completion Q L) (S) (Succ (lift_completion Q L)) I (Succ (lift_completion Q L))))
 (MR2:derives G (ArithmeticCheckerFacts.model (syntax_limit Q L) R2 (Succ (syntax_limit Q L))))
 (MT2:derives G (ArithmeticHereditaryFacts.model (data_worker Q L) (R2) (Succ (syntax_limit Q L)) T2 (Succ (data_worker Q L))))
 (MS2:derives G (ArithmeticCheckerFacts.model (completion_limit Q L) S2 (Succ (completion_limit Q L))))
 (MM2:derives G (ArithmeticEnvironmentMapProgram.model (map_limit Q L) (S2) (Succ (completion_limit Q L)) M2 (Succ (map_limit Q L))))
 (MU2:derives G (ArithmeticHereditaryFacts.model (lookup_limit Q L) (R2) (Succ (syntax_limit Q L)) U2 (Succ (lookup_limit Q L))))
 (MV2:derives G (ArithmeticHereditaryFacts.model (destination Q L) (S2) (Succ (completion_limit Q L)) V2 (Succ (destination Q L))))
: derives G (ArithmeticBoundedWorkerSetup.conditions (instance Q L R0 R1 T1 A O S U M F V I R2 T2 S2 M2 U2 V2)).
Proof.
 unfold ArithmeticBoundedWorkerSetup.conditions.
 apply and_intro;[exact HQ|].
 apply and_intro.
 - unfold ArithmeticHereditaryNaturalitySetup.conditions.
   apply and_intro.
   + unfold ArithmeticEnvironmentAlignmentSetup.conditions.
     apply and_intro.
     * unfold ArithmeticEnvironmentMapSetup.conditions.
       apply and_intro;[exact MR2|].
       apply and_intro;[exact MT2|].
       apply and_intro;[exact MS2|].
       apply and_intro;[exact MM2|].
       apply and_intro;[apply completion_cover_0|].
       apply and_intro;[apply completion_cover_2|apply map_cover].
     * apply alignment_cover.
   + apply and_intro;[apply completion_cover_3|].
     apply and_intro;[exact MU2|apply reflexive].
 - apply and_intro.
   + apply ArithmeticIteratedEnvironmentModelConditions.from_models;assumption.
   + apply and_intro;[exact MR0|].
     apply and_intro;[exact MV2|].
     apply and_intro;[exact HL|].
     apply and_intro;[apply syntax_cover_0|].
     apply and_intro;[apply data_cover_0|].
     apply and_intro;[apply lift_depth_cover|].
     apply and_intro;[apply reflexive|].
     apply and_intro;[apply completion_cover_1|].
     apply and_intro;[apply data_cover_1|].
     apply and_intro;[apply completion_cover_4|].
     apply and_intro;[apply destination_cover_2|].
     apply and_intro;[apply destination_cover_3|].
     apply and_intro;[apply destination_cover_4|].
     apply and_intro;[apply destination_cover_1|].
     apply and_intro;[apply destination_cover_0|].
     apply and_intro;[apply completion_cover_5|].
     apply and_intro;[apply lift_base_cover|].
     apply and_intro;[apply reflexive|].
     apply and_intro;[apply syntax_cover_1|].
     apply and_intro;[apply data_cover_2|].
     apply and_intro;[apply syntax_cover_2|].
     apply and_intro;[apply data_cover_3|].
     apply and_intro;[apply syntax_cover_3|].
     apply and_intro;[apply syntax_cover_4|].
     apply and_intro;[apply data_cover_4|].
     apply and_intro;[apply syntax_cover_5|].
     apply and_intro;[apply data_cover_5|].
     apply and_intro;[apply syntax_cover_6|].
     apply and_intro;[apply syntax_cover_7|].
     apply and_intro;[apply data_cover_6|].
     apply eq_reflexivity.
Defined.
End ArithmeticBoundedWorkerModelConditions.
Print Assumptions ArithmeticBoundedWorkerModelConditions.from_models.
