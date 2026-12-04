(** Initialize the numerical counter and both literal prefix states. Only
    current input bounds and actual original well-formedness are used. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDigitBounds ArithmeticTreeCodes ArithmeticPairEnvelope
 ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticJointWorkerIteration ArithmeticJointWorkerHelpers
 ArithmeticJointWorkerReserve ArithmeticJointWorkerState ArithmeticTypedOffsetPrefix ArithmeticBinderPrefixes ArithmeticJointFrameSyntax.
Module ArithmeticJointFrameInitial.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDigitBounds.ArithmeticDigitBounds
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticPairEnvelope.ArithmeticPairEnvelope.
Definition numerical G N B b h L C
 (HL:derives G (Le (numeral 5) L)) (HS:derives G (envelope b L))
 (HN:derives G (envelope L (ArithmeticHereditaryNormalSetup.worker_bound N)))
 (HC:derives G (envelope L C))
 (SB:derives G (Le (ArithmeticHereditaryNormalSetup.syntax_bound N) B))
 (NB:derives G (Le (ArithmeticHereditaryNormalSetup.normal_bound N) B))
 (EB:derives G (Le (ArithmeticHereditaryNormalSetup.entry_bound N) B)) :
 derives G (ArithmeticJointWorkerState.state N B b h Zero L C).
Proof.
 apply and_intro;[exact HL|apply and_intro;[apply ArithmeticOrderDeductions.zero|]].
 apply and_intro;[exact (ArithmeticJointWorkerIteration.initial G b L HS)|].
 apply and_intro;[exact HN|apply and_intro;[exact HC|]].
 unfold ArithmeticJointWorkerReserve.helpers.
 apply and_intro;[eapply transitive;[exact SB|apply ArithmeticJointWorkerHelpers.reserve_initial]|].
 apply and_intro;eapply transitive;[exact NB|apply ArithmeticJointWorkerHelpers.reserve_initial|exact EB|apply ArithmeticJointWorkerHelpers.reserve_initial].
Defined.
Definition prefixes G P Q m C n D
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions Q))
 (WP:derives G (ArithmeticCheckerFacts.fact (ArithmeticTypingOffsetParameters.src_aux P)
 (Succ (ArithmeticTypingOffsetParameters.src_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [m;C]))
 (WQ:derives G (ArithmeticCheckerFacts.fact (ArithmeticTypingOffsetParameters.src_aux Q)
 (Succ (ArithmeticTypingOffsetParameters.src_bound Q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [n;D])) :
 derives G (ArithmeticBinderPrefixes.state P Q m C n D Zero m C n D).
Proof.
 apply and_intro;[apply symmetry;apply arithmetic,addition_zero|].
 apply and_intro;[apply symmetry;apply arithmetic,addition_zero|].
 apply and_intro;[exact (ArithmeticTypedOffsetPrefix.initial G P m C MP WP)|exact (ArithmeticTypedOffsetPrefix.initial G Q n D MQ WQ)].
Defined.
Definition initialize G P Q N B b h L C m Cb n Db
 (HC:derives G (ArithmeticJointWorkerState.state N B b h Zero L C))
 (EC:derives G (Le Cb C)) (FC:derives G (Le Db C))
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions Q))
 (WP:derives G (ArithmeticCheckerFacts.fact (ArithmeticTypingOffsetParameters.src_aux P)
 (Succ (ArithmeticTypingOffsetParameters.src_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [m;Cb]))
 (WQ:derives G (ArithmeticCheckerFacts.fact (ArithmeticTypingOffsetParameters.src_aux Q)
 (Succ (ArithmeticTypingOffsetParameters.src_bound Q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [n;Db])) :
 derives G (ArithmeticJointFrameSyntax.frame P Q N B b h Zero L C m Cb n Db Zero m Cb n Db).
Proof.
 apply and_intro;[exact HC|apply and_intro;[apply reflexive|]].
 apply and_intro;[exact EC|apply and_intro;[exact FC|exact (prefixes G P Q m Cb n Db MP MQ WP WQ)]].
Defined.
End ArithmeticJointFrameInitial.
Print Assumptions ArithmeticJointFrameInitial.numerical.
Print Assumptions ArithmeticJointFrameInitial.prefixes.
Print Assumptions ArithmeticJointFrameInitial.initialize.
