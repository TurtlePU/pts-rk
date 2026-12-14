(** All model and numerical premises of constructive transport are supplied
    at the fixed acyclic carriers; no operation totality is used here. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup ArithmeticHereditaryNaturalitySetup ArithmeticEnvironmentAlignmentSetup ArithmeticEnvironmentMapSetup ArithmeticMappedLookupConstruction ArithmeticIdentityAlignmentSyntax ArithmeticIteratedEnvironmentModelConditions ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionLimits ArithmeticCheckerFacts ArithmeticHereditaryFacts ArithmeticVariableEnvironmentProgram ArithmeticOffsetShiftProgram ArithmeticOffsetEnvironmentProgram ArithmeticEnvironmentMapProgram.
Module ArithmeticWorkerConstructionModelConditions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticWorkerConstructionLimits.ArithmeticWorkerConstructionLimits.
Definition from_models G Q R0 R1 H1 A1 T1 A O S U M F V I R2 T2 S2 M2 U2 V2
 (HQ:derives G (ArithmeticHereditaryNormalSetup.conditions Q))
 (MR0:derives G (ArithmeticCheckerFacts.model (scope_limit Q) R0 (Succ (scope_limit Q))))
 (MR1:derives G (ArithmeticCheckerFacts.model (root_base Q) R1 (Succ (root_base Q))))
 (MH1:derives G (ArithmeticHereditaryFacts.model (root_base Q) (R1) (Succ (root_base Q)) H1 (Succ (root_base Q))))
 (MA1:derives G (ArithmeticVariableEnvironmentProgram.model (root_base Q) (R1) (Succ (root_base Q)) A1 (Succ (root_base Q))))
 (MT1:derives G (ArithmeticHereditaryFacts.model (root_source Q) (R1) (Succ (root_base Q)) T1 (Succ (root_source Q))))
 (MA:derives G (ArithmeticCheckerFacts.model (lift_offset Q) A (Succ (lift_offset Q))))
 (MO:derives G (ArithmeticOffsetShiftProgram.model (lift_offset Q) (A) (Succ (lift_offset Q)) O (Succ (lift_offset Q))))
 (MS:derives G (ArithmeticCheckerFacts.model (lift_completion Q) S (Succ (lift_completion Q))))
 (MU:derives G (ArithmeticHereditaryFacts.model (lift_completion Q) (S) (Succ (lift_completion Q)) U (Succ (lift_completion Q))))
 (MM:derives G (ArithmeticOffsetEnvironmentProgram.model (lift_map Q) (O) (Succ (lift_offset Q)) M (Succ (lift_map Q))))
 (MF:derives G (ArithmeticOffsetEnvironmentProgram.model (lift_append Q) (Zero) (Zero) F (Succ (lift_append Q))))
 (MV:derives G (ArithmeticHereditaryFacts.model (lift_target Q) (S) (Succ (lift_completion Q)) V (Succ (lift_target Q))))
 (MI:derives G (ArithmeticVariableEnvironmentProgram.model (lift_completion Q) (S) (Succ (lift_completion Q)) I (Succ (lift_completion Q))))
 (MR2:derives G (ArithmeticCheckerFacts.model (transport_syntax Q) R2 (Succ (transport_syntax Q))))
 (MT2:derives G (ArithmeticHereditaryFacts.model (transport_worker Q) (R2) (Succ (transport_syntax Q)) T2 (Succ (transport_worker Q))))
 (MS2:derives G (ArithmeticCheckerFacts.model (transport_completion Q) S2 (Succ (transport_completion Q))))
 (MM2:derives G (ArithmeticEnvironmentMapProgram.model (transport_map Q) (S2) (Succ (transport_completion Q)) M2 (Succ (transport_map Q))))
 (MU2:derives G (ArithmeticHereditaryFacts.model (transport_lookup Q) (R2) (Succ (transport_syntax Q)) U2 (Succ (transport_lookup Q))))
 (MV2:derives G (ArithmeticHereditaryFacts.model (destination Q) (S2) (Succ (transport_completion Q)) V2 (Succ (destination Q))))
: derives G (ArithmeticWorkerConstructionSetup.conditions (instance Q R0 R1 H1 A1 T1 A O S U M F V I R2 T2 S2 M2 U2 V2)).
Proof.
 unfold ArithmeticWorkerConstructionSetup.conditions.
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
       apply and_intro;[apply completion_syntax_cover|].
       apply and_intro;[apply completion_interchange_cover|apply map_cover].
     * apply alignment_cover.
   + apply and_intro;[apply completion_zero_cover|].
     apply and_intro;[exact MU2|apply reflexive].
 - apply and_intro.
   + apply ArithmeticIteratedEnvironmentModelConditions.from_models;assumption.
   + apply and_intro;[exact MR0|].
     apply and_intro;[exact MH1|].
     apply and_intro;[exact MA1|].
     apply and_intro;[exact MV2|].
     apply and_intro;[apply source_scope_cover|].
     apply and_intro;[apply normal_scope_cover|].
     apply and_intro;[apply source_syntax_cover|].
     apply and_intro;[apply source_worker_cover|].
     apply and_intro;[apply root_depth_cover|].
     apply and_intro;[apply lift_syntax_cover|].
     apply and_intro;[apply lift_worker_cover|].
     apply and_intro;[apply lift_output_cover|].
     apply and_intro;[apply base_syntax_cover|].
     apply and_intro;[apply root_worker_cover|].
     apply and_intro;[apply root_shift_cover|].
     apply and_intro;[apply root_identity_cover|].
     apply and_intro;[apply reflexive|].
     apply and_intro;[apply source_output_cover|].
     apply and_intro;[apply completion_composite_cover|].
     apply and_intro;[apply destination_replace_cover|].
     apply and_intro;[apply destination_apply_cover|].
     apply and_intro;[apply destination_substitute_cover|].
     apply and_intro;[apply destination_lookup_cover|].
     apply and_intro;[apply destination_worker_cover|].
     apply and_intro;[apply completion_scope_cover|].
     apply eq_reflexivity.
Defined.
End ArithmeticWorkerConstructionModelConditions.
Print Assumptions ArithmeticWorkerConstructionModelConditions.from_models.
