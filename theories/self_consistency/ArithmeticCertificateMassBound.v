(** Every actual mass fact gives an elementary code envelope, by bounded EA
    induction on mass. Neither native tree decoding nor soundness is used. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions
 ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticCheckerProgram
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticCallSyntax
 ArithmeticCertificateMassProgram ArithmeticCertificateMassViews ArithmeticCertificateMassEnvelope ArithmeticCertificateMassSyntax
 ArithmeticTreeCodes.
Module ArithmeticCertificateMassBound.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticCertificateMassProgram.ArithmeticCertificateMassProgram ArithmeticCertificateMassViews.ArithmeticCertificateMassViews
 ArithmeticCertificateMassEnvelope.ArithmeticCertificateMassEnvelope ArithmeticCertificateMassSyntax.ArithmeticCertificateMassSyntax.

Definition opaque_branch G V H c s : branch opaque_rule G V Zero Zero H (Succ V) (query c s) (holds s c).
Proof.
 unfold branch;rewrite opaque_size;unfold raise;rewrite holds_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C opaque_rule Zero Zero H (Succ V) Context [Var 0;Succ (Var 0)] [c;s] 0 eq_refl (here _ _)) as EC;
 pose proof (argument C opaque_rule Zero Zero H (Succ V) Context [Var 0;Succ (Var 0)] [c;s] 1 eq_refl (here _ _)) as ES end.
 rewrite opaque_size in EC,ES;cbn [nth] in EC,ES.
 eapply equal;[exact ES|exact EC|apply ArithmeticCertificateMassEnvelope.opaque].
Defined.
Definition pair_branch G V H c s (HP:derives G (before (property V H) s)) :
 branch pair_rule G V Zero Zero H (Succ V) (query c s) (holds s c).
Proof.
 pose proof (push 4 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 unfold branch;rewrite pair_size;unfold raise;rewrite holds_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C pair_rule Zero Zero H (Succ V) Context
 [pair_term (Var 0) (Var 1);Succ (Add (Var 2) (Var 3))] [c;s] 0 eq_refl (here _ _)) as EC;
 pose proof (argument C pair_rule Zero Zero H (Succ V) Context
 [pair_term (Var 0) (Var 1);Succ (Add (Var 2) (Var 3))] [c;s] 1 eq_refl (here _ _)) as ES;
 pose proof (recursive_premise C pair_rule Zero Zero H (Succ V) (query c s)
 0 Context [Var 0;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HA;
 pose proof (recursive_premise C pair_rule Zero Zero H (Succ V) (query c s)
 1 Context [Var 1;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HB end.
 rewrite pair_size in EC,ES,HA,HB;cbn [nth] in EC,ES.
 eapply equal;[exact ES|exact EC|apply ArithmeticCertificateMassEnvelope.pair].
 - eapply use_at;[eapply prior_value;[apply under;exact PP|]|exact HA].
   eapply right_equality;[exact ES|apply successor_monotone,extend_right].
 - eapply use_at;[eapply prior_value;[apply under;exact PP|]|exact HB].
   eapply right_equality;[exact ES|apply successor_monotone,extend_left].
Defined.
Definition point_step G V H c s (HM:derives G (model V H))
 (HP:derives G (before (property V H) s)) (HF:derives G (fact V H c s)) : derives G (holds s c).
Proof.
 eapply cases;[|exact HM|exact HF];split;[apply opaque_branch|];split;[apply pair_branch;exact HP|exact tt].
Defined.
Definition at_step G V H s (HM:derives G (model V H))
 (HP:derives G (before (property V H) s)) : derives G (at_mass V H s).
Proof.
 pose proof (push 1 V G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 1 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply point_step;[relax PM|relax PP|apply here].
Defined.
Definition all_envelopes G V H (HM:derives G (model V H)) : derives G (All (property V H)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite model_rename in PM.
 apply all_intro,imp_intro;eapply at_step;[apply under;exact PM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property V H)) end;apply here.
Defined.
Definition bound G V H c s (HM:derives G (model V H)) (HF:derives G (fact V H c s)) : derives G (holds s c).
Proof.
 pose proof (all_elim G _ s (all_envelopes G V H HM)) as K;rewrite property_inst in K.
 exact (use_at G V H s c K HF).
Defined.
End ArithmeticCertificateMassBound.
