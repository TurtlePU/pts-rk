(** Closed bounded reconstruction of pure lookup. A bound on the final head bounds every recursive head; no carrier inclusion or external-table agreement is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStructuralCallBounds ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticEnvironmentLookupReconstructionSyntax.
Module ArithmeticEnvironmentLookupReconstruction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryFacts.ArithmeticHereditaryFacts ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticEnvironmentLookupReconstructionSyntax.ArithmeticEnvironmentLookupReconstructionSyntax.
Definition clause (step:bool):=if step then get_successor else get_zero.
Definition index (step:bool):=if step then Succ (Var 2) else Zero.
Definition value (step:bool):=if step then Var 3 else Var 1.
Lemma head_exact step : ArithmeticHornProofs.ArithmeticHornProofs.head (body (clause step))=
 query EnvGet [binary GExtend (Var 0) (Var 1);index step;value step].
Proof. destruct step;reflexivity. Qed.
Definition smaller_head G X a i v : derives G
 (Le (query EnvGet [X;i;v]) (query EnvGet [binary GExtend X a;Succ i;v])).
Proof.
 unfold query,invoke;cbn [tuple_term].
 apply pair_monotone;[apply reflexive|].
 apply pair_monotone;[apply forget_successor,first_bound|].
 apply pair_monotone;[apply successor_right,reflexive|apply reflexive].
Defined.
Definition point_case G step W R d T V S e U E i v
 (MU:derives G (model V S e U (Succ V)))
 (HP:derives G (before (property T W U V) E))
 (HB:derives G (Le (query EnvGet [E;i;v]) V)) :
 branch (clause step) G W R d T (Succ W) (query EnvGet [E;i;v])
 (And (Le (Succ v) E) (fact U (Succ V) EnvGet [E;i;v])).
Proof.
 unfold branch;set (m:=local_count (body (clause step))) in *.
 pose proof (push m W G _ MU) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push m W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push m W G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;rewrite query_rename in PB;cbn [map] in PB.
 unfold raise;cbn [rename_formula];rewrite fact_rename;cbn [map rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C (clause step) R d T (Succ W) (slot EnvGet)
 [binary GExtend (Var 0) (Var 1);index step;value step] [E;i;v] 0 (head_exact step) (here _ _)) as HE;
 pose proof (argument C (clause step) R d T (Succ W) (slot EnvGet)
 [binary GExtend (Var 0) (Var 1);index step;value step] [E;i;v] 1 (head_exact step) (here _ _)) as HI;
 pose proof (argument C (clause step) R d T (Succ W) (slot EnvGet)
 [binary GExtend (Var 0) (Var 1);index step;value step] [E;i;v] 2 (head_exact step) (here _ _)) as HV;
 assert (BN:derives C (Le (query EnvGet [binary GExtend (Var 0) (Var 1);index step;value step]) (up m V))) by
 (eapply left_equality;[|apply under;exact PB];apply symmetry,call_equal;split;[exact HE|split;[exact HI|split;[exact HV|exact tt]]])
 end.
 match goal with |-derives ?C _=>
 assert (HD:derives C (And (Le (Succ (value step)) (binary GExtend (Var 0) (Var 1)))
 (fact (up m U) (Succ (up m V)) EnvGet [binary GExtend (Var 0) (Var 1);index step;value step])))
 end.
 { destruct step.
 - cbn [clause index value] in *;unfold m in *;cbn [local_count] in *.
   match goal with |-derives ?C _=>
   pose proof (recursive_premise C get_successor R d T (Succ W) (query EnvGet [E;i;v])
   0 (slot EnvGet) [Var 0;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HC;
   assert (HN:derives C (And (Le (Succ (Var 3)) (Var 0))
     (fact (up 4 U) (Succ (up 4 V)) EnvGet [Var 0;Var 2;Var 3]))) by
   (eapply use_at;[eapply prior_value;[apply under;exact PP|eapply right_equality;[exact HE|apply first_bound]]|exact HC|
    eapply transitive;[apply smaller_head|exact BN]])
   end.
   apply and_intro.
   + eapply transitive;[eapply and_left;exact HN|apply forget_successor,first_bound].
   + eapply ArithmeticHereditaryConstructors.get_successor;[apply under;exact PM|eapply and_right;exact HN|exact BN].
 - cbn [clause index value] in *;unfold m in *;cbn [local_count] in *.
   apply and_intro;[apply second_bound|].
   eapply ArithmeticHereditaryConstructors.get_zero;[apply under;exact PM|exact BN]. }
 apply and_intro.
 - eapply right_equality;[exact HE|].
   eapply left_equality;[apply successor;exact HV|eapply and_left;exact HD].
 - eapply transport;[|eapply and_right;exact HD];split;[exact HE|split;[exact HI|split;[exact HV|exact tt]]].
Defined.
Definition point_step G W R d T V S e U E i v
 (MT:derives G (model W R d T (Succ W))) (MU:derives G (model V S e U (Succ V)))
 (HP:derives G (before (property T W U V) E))
 (HF:derives G (fact T (Succ W) EnvGet [E;i;v]))
 (HB:derives G (Le (query EnvGet [E;i;v]) V)) : derives G (And (Le (Succ v) E) (fact U (Succ V) EnvGet [E;i;v])).
Proof.
 eapply cases;[|exact MT|exact HF].
 split;[exact (point_case G false W R d T V S e U E i v MU HP HB)|].
 split;[exact (point_case G true W R d T V S e U E i v MU HP HB)|exact tt].
Defined.
Definition at_step G W R d T V S e U E
 (MT:derives G (model W R d T (Succ W))) (MU:derives G (model V S e U (Succ V)))
 (HP:derives G (before (property T W U V) E)) : derives G (at_code T W U V E).
Proof.
 pose proof (push 2 W G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
 pose proof (push 2 W G _ MU) as PU;unfold raise in PU;rewrite model_rename in PU.
 pose proof (push 2 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 2 apply imp_intro.
 eapply point_step;[relax PT|relax PU|relax PP|apply under,here|apply here].
Defined.
Definition all_reconstructed G W R d T V S e U
 (MT:derives G (model W R d T (Succ W))) (MU:derives G (model V S e U (Succ V))) :
 derives G (All (property T W U V)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite model_rename in PT.
 pose proof (renaming _ _ Datatypes.S MU) as PU;rewrite model_rename in PU.
 apply all_intro,imp_intro;eapply at_step;[relax PT|relax PU|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property T W U V)) end;apply here.
Defined.
Definition reconstruct G W R d T V S e U E i v
 (MT:derives G (model W R d T (Succ W))) (MU:derives G (model V S e U (Succ V)))
 (HF:derives G (fact T (Succ W) EnvGet [E;i;v]))
 (HB:derives G (Le (query EnvGet [E;i;v]) V)) : derives G (fact U (Succ V) EnvGet [E;i;v]).
Proof.
 pose proof (all_elim G _ E (all_reconstructed G W R d T V S e U MT MU)) as H;rewrite property_inst in H.
 eapply and_right;exact (use_at G T W U V E i v H HF HB).
Defined.
Definition value_bound G W R d T E i v (MT:derives G (model W R d T (Succ W)))
 (HF:derives G (fact T (Succ W) EnvGet [E;i;v])) : derives G (Le (Succ v) E).
Proof.
 pose proof (all_elim G _ E (all_reconstructed G W R d T W R d T MT MT)) as H;rewrite property_inst in H.
 eapply and_left;exact (use_at G T W T W E i v H HF (reflects G _ _ (and_left _ _ _ HF))).
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 11
 (Imp (model (Var 10) (Var 9) (Var 8) (Var 7) (Succ (Var 10)))
 (Imp (model (Var 6) (Var 5) (Var 4) (Var 3) (Succ (Var 6)))
 (Imp (fact (Var 7) (Succ (Var 10)) EnvGet [Var 2;Var 1;Var 0])
 (Imp (Le (query EnvGet [Var 2;Var 1;Var 0]) (Var 6))
 (fact (Var 3) (Succ (Var 6)) EnvGet [Var 2;Var 1;Var 0]))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 11 apply all_intro;do 4 apply imp_intro;eapply reconstruct;[do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here]. Defined.

End ArithmeticEnvironmentLookupReconstruction.
