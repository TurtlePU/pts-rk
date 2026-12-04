(** Actual field bounds suffice for envelope reindexing. Model inclusion
    transports existing traces when the genuine external table grows. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCallEnvelope ArithmeticCallSyntax ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticPairEnvelope
 ArithmeticCheckerFacts ArithmeticPositiveMonotonicity ArithmeticRelativeModelCarrier ArithmeticReadbackTraceProgram
 ArithmeticReadbackTraceCarrier ArithmeticReadbackTraceBounds.
Module ArithmeticReadbackTraceEnlargementBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticPairEnvelope.ArithmeticPairEnvelope
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticPositiveMonotonicity.ArithmeticPositiveMonotonicity
 ArithmeticReadbackTraceProgram.ArithmeticReadbackTraceProgram ArithmeticReadbackTraceBounds.ArithmeticReadbackTraceBounds.
Definition field_cap D b:=Add (Exp b) D.
Definition limit D b:=ArithmeticReadbackTraceCarrier.limit (field_cap D b) b.
Lemma limit_rename D b f : rename_term f (limit D b)=limit (rename_term f D) (rename_term f b).
Proof. unfold limit;rewrite ArithmeticReadbackTraceCarrier.limit_rename;reflexivity. Qed.
Lemma limit_subst D b f : subst_term f (limit D b)=limit (subst_term f D) (subst_term f b).
Proof. unfold limit;rewrite ArithmeticReadbackTraceCarrier.limit_subst;reflexivity. Qed.
Definition root_field G D b x (HX:derives G (envelope b x)) : derives G (Le x (field_cap D b)).
Proof. eapply transitive;[|apply extend_right]. eapply transitive;[apply extend_right|exact HX]. Defined.
Definition head_bound G normal D W b n t d u (HC:derives G (Le (limit D b) W))
 (HD:derives G (Le d D)) (BG:derives G (bounds b n t u)) : derives G (Le (query normal b n t d u) W).
Proof.
 eapply ArithmeticReadbackTraceCarrier.head_bound;[exact HC| | | |].
 - apply root_field;eapply and_left;exact BG.
 - apply root_field;eapply and_left;eapply and_right;exact BG.
 - eapply transitive;[exact HD|apply extend_left].
 - apply root_field;eapply and_right;eapply and_right;exact BG.
Defined.
Definition root_enlarge G e b n t u (HE:derives G (Le e b)) (HB:derives G (bounds e n t u)) : derives G (bounds b n t u).
Proof. apply and_intro;[eapply enlarge;[exact HE|eapply and_left;exact HB]|apply and_intro];
 eapply enlarge;[exact HE|eapply and_left;eapply and_right;exact HB|exact HE|eapply and_right;eapply and_right;exact HB]. Defined.
Definition fact_inclusion G V W T m R p H U normal e n t d u
 (HV:derives G (Le V W)) (HB:derives G (Le m p)) (HI:derives G (included T R m))
 (MH:derives G (model V T m H)) (MU:derives G (model W R p U))
 (HF:derives G (fact V H normal e n t d u)) : derives G (fact W U normal e n t d u).
Proof.
 apply and_intro.
 - eapply transitive;[eapply and_left;exact HF|apply successor_monotone;exact HV].
 - eapply use_included;[exact (ArithmeticRelativeModelCarrier.included_models G program V W T m R p H U HV HB HI MH MU)|
   eapply and_left;exact HF|eapply and_right;exact HF].
Defined.
End ArithmeticReadbackTraceEnlargementBounds.
Print Assumptions ArithmeticReadbackTraceEnlargementBounds.head_bound.
Print Assumptions ArithmeticReadbackTraceEnlargementBounds.fact_inclusion.
