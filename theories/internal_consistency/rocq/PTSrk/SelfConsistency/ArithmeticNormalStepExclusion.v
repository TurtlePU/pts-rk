(** Existing normal forms admit no step of the deterministic graph. The proof is bounded EA source induction, sharing all six structural cases and using the already proved normal-versus-weak exclusion. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticNormalStepProgram ArithmeticNormalStepExclusionSyntax ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticNormalViews ArithmeticNormalAtomicView ArithmeticAtomicNormalPromotion ArithmeticNormalWeakExclusion ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeHornActions ArithmeticHornProofs.
Module ArithmeticNormalStepExclusion.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalStepProgram.ArithmeticNormalStepProgram ArithmeticNormalStepExclusionSyntax.ArithmeticNormalStepExclusionSyntax ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticHornProofs.ArithmeticHornProofs.

Definition normal_children G q N R m T n a b (HM:derives G (ArithmeticNormalizedFacts.model N R m T (Succ N)))
 (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ N) ArithmeticNormalizedProgram.Normal [n;binary (tag q) a b])) :
 derives G (And (ArithmeticNormalizedFacts.fact T (Succ N) ArithmeticNormalizedProgram.Normal [n;a])
 (ArithmeticNormalizedFacts.fact T (Succ N) ArithmeticNormalizedProgram.Normal [next q n;b])).
Proof.
 destruct q.
 - eapply (ArithmeticNormalViews.node_children _ PiNode);[exact HM|].
   eapply ArithmeticNormalAtomicView.normal_atomic;[discriminate|exact HM|exact HF].
 - exact (ArithmeticNormalViews.node_children G LamNode N R m T (Succ N) n a b HM HF).
 - pose proof (ArithmeticNormalAtomicView.normal_atomic G TApp N R m T (Succ N) n _ ltac:(discriminate) HM HF) as H.
   pose proof (ArithmeticNormalViews.node_children G AppNode N R m T (Succ N) n a b HM H) as HC.
   apply and_intro;[eapply ArithmeticAtomicNormalPromotion.atomic_normal;[exact HM|eapply and_left;exact HC]|eapply and_right;exact HC].
Defined.
Definition weak_branch G N R m T V U s n u
 (HM:derives G (ArithmeticNormalizedFacts.model N R m T (Succ N)))
 (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ N) ArithmeticNormalizedProgram.Normal [n;s])) :
 branch weak_rule G V T (Succ N) U (Succ V) (query Step [n;s;u]) Bot.
Proof.
 pose proof (push 4 V G _ HM) as PM;unfold raise in PM;rewrite ArithmeticNormalizedFacts.model_rename in PM.
 pose proof (push 4 V G _ HF) as PF;unfold raise in PF;rewrite ArithmeticNormalizedFacts.fact_rename in PF;cbn [map rename_term] in PF.
 unfold branch;rewrite weak_size.
 match goal with |-derives ?C _=>
 pose proof (argument C weak_rule T (Succ N) U (Succ V) Context [Var 0;Var 1;Var 3] [n;s;u] 0 eq_refl (here _ _)) as HN;
 pose proof (argument C weak_rule T (Succ N) U (Succ V) Context [Var 0;Var 1;Var 3] [n;s;u] 1 eq_refl (here _ _)) as HT;
 pose proof (external_premise C weak_rule T (Succ N) U (Succ V) (query Step [n;s;u]) 0
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [Var 0;Var 1;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HW
 end.
 eapply (ArithmeticNormalWeakExclusion.normal_no_weak _ true);[apply under;exact PM| |exact HW].
 eapply ArithmeticFactTransport.transport;[|apply under;exact PF].
 split;[apply symmetry;exact HN|split;[apply symmetry;exact HT|exact tt]].
Defined.
Definition node_rule q (side:bool):=if side then left_rule q else right_rule q.
Definition node_arguments q (side:bool):=[Var 0;binary (tag q) (Var 1) (Var 2);
 binary (tag q) (if side then Var 3 else Var 1) (if side then Var 2 else Var 3)].
Definition child_context q (side:bool):=if side then Var 0 else next q (Var 0).
Definition child (side:bool):=if side then Var 1 else Var 2.
Lemma node_size q side : local_count (body (node_rule q side))=4.
Proof. destruct side;[apply left_size|apply right_size]. Qed.
Lemma node_head q side : head (body (node_rule q side))=query Step (node_arguments q side).
Proof. destruct side,q;reflexivity. Qed.
Definition node_branch G q side N R m T V U s n u
 (HM:derives G (ArithmeticNormalizedFacts.model N R m T (Succ N)))
 (HP:derives G (before (property N V T U) s))
 (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ N) ArithmeticNormalizedProgram.Normal [n;s])) :
 branch (node_rule q side) G V T (Succ N) U (Succ V) (query Step [n;s;u]) Bot.
Proof.
 pose proof (push 4 V G _ HM) as PM;unfold raise in PM;rewrite ArithmeticNormalizedFacts.model_rename in PM.
 pose proof (push 4 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 4 V G _ HF) as PF;unfold raise in PF;rewrite ArithmeticNormalizedFacts.fact_rename in PF;cbn [map rename_term] in PF.
 unfold branch;rewrite node_size.
 match goal with |-derives ?C _=>
 pose proof (argument C (node_rule q side) T (Succ N) U (Succ V) Context (node_arguments q side) [n;s;u] 0 (node_head q side) (here _ _)) as HN;
 pose proof (argument C (node_rule q side) T (Succ N) U (Succ V) Context (node_arguments q side) [n;s;u] 1 (node_head q side) (here _ _)) as HT;
 pose proof (recursive_premise C (node_rule q side) T (Succ N) U (Succ V) (query Step [n;s;u]) 0 Context
 [child_context q side;child side;Var 3] ltac:(destruct side,q;cbn;lia) ltac:(destruct side,q;reflexivity) (here _ _)) as HS
 end.
 rewrite node_size in HN,HT,HS;cbn [node_arguments nth] in HN,HT.
 match goal with |-derives ?C _=>assert (PN:derives C (ArithmeticNormalizedFacts.fact (up 4 T) (Succ (up 4 N)) ArithmeticNormalizedProgram.Normal
 [Var 0;binary (tag q) (Var 1) (Var 2)])) by
 (eapply ArithmeticFactTransport.transport;[|apply under;exact PF];split;[apply symmetry;exact HN|split;[apply symmetry;exact HT|exact tt]]);
 pose proof (normal_children C q (up 4 N) (up 4 R) (up 4 m) (up 4 T) (Var 0) (Var 1) (Var 2) (under _ _ _ PM) PN) as PC
 end.
 eapply (use_at _ (up 4 N) (up 4 V) (up 4 T) (up 4 U) (child side) (child_context q side) (Var 3)).
 - eapply prior_value;[apply under;exact PP|eapply right_equality;[exact HT|destruct side;[apply first_bound|apply second_bound]]].
 - destruct side;[eapply and_left|eapply and_right];exact PC.
 - exact HS.
Defined.
Definition point_step G N R m T V U s n u
 (HM:derives G (ArithmeticNormalizedFacts.model N R m T (Succ N)))
 (MS:derives G (model V T (Succ N) U)) (HP:derives G (before (property N V T U) s))
 (HF:derives G (ArithmeticNormalizedFacts.fact T (Succ N) ArithmeticNormalizedProgram.Normal [n;s]))
 (HS:derives G (fact V U Step [n;s;u])) : derives G Bot.
Proof.
 eapply cases;[|exact MS|exact HS].
 split;[exact (weak_branch G N R m T V U s n u HM HF)|].
 split;[exact (node_branch G PiNode true N R m T V U s n u HM HP HF)|].
 split;[exact (node_branch G PiNode false N R m T V U s n u HM HP HF)|].
 split;[exact (node_branch G LamNode true N R m T V U s n u HM HP HF)|].
 split;[exact (node_branch G LamNode false N R m T V U s n u HM HP HF)|].
 split;[exact (node_branch G AppNode true N R m T V U s n u HM HP HF)|].
 split;[exact (node_branch G AppNode false N R m T V U s n u HM HP HF)|exact tt].
Defined.
Definition at_step G N R m T V U s (HM:derives G (ArithmeticNormalizedFacts.model N R m T (Succ N)))
 (MS:derives G (model V T (Succ N) U)) (HP:derives G (before (property N V T U) s)) : derives G (at_code N V T U s).
Proof.
 pose proof (push 2 V G _ HM) as PM;unfold raise in PM;rewrite ArithmeticNormalizedFacts.model_rename in PM.
 pose proof (push 2 V G _ MS) as PS;unfold raise in PS;rewrite model_rename in PS.
 pose proof (push 2 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
 eapply point_step;[relax PM|relax PS|relax PP|apply under,here|apply here].
Defined.
Definition all_excluded G N R m T V U (HM:derives G (ArithmeticNormalizedFacts.model N R m T (Succ N)))
 (MS:derives G (model V T (Succ N) U)) : derives G (All (property N V T U)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite ArithmeticNormalizedFacts.model_rename in PM.
 pose proof (renaming _ _ Datatypes.S MS) as PS;rewrite model_rename in PS.
 apply all_intro,imp_intro;eapply at_step;[apply under;exact PM|apply under;exact PS|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property N V T U)) end;apply here.
Defined.
Definition no_step G N R m T V U n s u (HM:derives G (ArithmeticNormalizedFacts.model N R m T (Succ N)))
 (MS:derives G (model V T (Succ N) U))
 (HN:derives G (ArithmeticNormalizedFacts.fact T (Succ N) ArithmeticNormalizedProgram.Normal [n;s]))
 (HS:derives G (fact V U Step [n;s;u])) : derives G Bot.
Proof.
 pose proof (all_elim G _ s (all_excluded G N R m T V U HM MS)) as H;rewrite property_inst in H.
 exact (use_at G N V T U s n u H HN HS).
Defined.

End ArithmeticNormalStepExclusion.
