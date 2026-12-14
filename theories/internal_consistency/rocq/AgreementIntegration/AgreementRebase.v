(** Lift an existential signed row when both the original checker and its
    six-rule receiver grow. The physical certificate survives the lift. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticPositiveMonotonicity.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From AgreementIntegration Require Import AgreementApplicationResult AgreementSymbolicProjection AgreementWitnessJoin.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition store G O T V H W R L Q op xs
 (raw:derives G(model O T(Succ O)))(dest_raw:derives G(model W R(Succ W)))(inc:derives G(Le O W))
 (src:derives G(TypingProgram.model V T(Succ O)H))(dst:derives G(TypingProgram.model L R(Succ W)Q))(le:derives G(Le V L))
 (input:derives G(fact H(Succ V)op xs)):derives G(fact Q(Succ L)op xs).
Proof.
 pose(I:=ArithmeticRelativeModelCarrier.included_models G TypingProgram.program _ _ _ _ _ _ _ _ le
 (ArithmeticSuccessorDeductions.successor_monotone _ _ _ inc)(ArithmeticModelCarrier.original_included _ _ _ _ _ inc raw dest_raw)src dst).
 apply and_intro;[eapply ArithmeticOrderDeductions.transitive;[exact(and_left _ _ _ input)|apply ArithmeticSuccessorDeductions.successor_monotone,le]|
 eapply ArithmeticPositiveMonotonicity.use_included;[exact I|exact(and_left _ _ _ input)|exact(and_right _ _ _ input)]].
Qed.
Definition lift G O T V H W R L Q n s t
 (raw:derives G(model O T(Succ O)))(dest_raw:derives G(model W R(Succ W)))(inc:derives G(Le O W))
 (src:derives G(TypingProgram.model V T(Succ O)H))(dst:derives G(TypingProgram.model L R(Succ W)Q))(le:derives G(Le V L))
 (d:derives G(witness V H n s t)):derives G(witness L Q n s t).
Proof.
 eapply(read _ _ _ _ _ _ _ d);intros J f w mv p;rewrite witness_ren.
 pose proof(mv _ raw)as sm;pose proof(mv _ dest_raw)as lg;rewrite model_rename in sm,lg.
 pose proof(mv _ src)as a;pose proof(mv _ dst)as b;rewrite model_ren in a,b.
 apply(seal _ _ _ _ w);exact(store _ _ _ _ _ _ _ _ _ _ _ sm lg(mv _ inc)a b(mv _ le)p).
Qed.
Print Assumptions lift.
