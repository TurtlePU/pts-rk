(** Construct the actual substitution root in carriers fixed by the original
    source-scope bound. The larger model is used only to identify a supplied
    Shift output with the freshly constructed small-model value. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticExponentLaws ArithmeticCallEnvelope ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryFacts ArithmeticVariableEnvironmentProgram ArithmeticVariableListBounds ArithmeticElementaryIdentityTotality ArithmeticShiftEnvelopes ArithmeticShiftOutputScope ArithmeticSingleEnvironmentSyntax ArithmeticSingleEnvironmentBounds ArithmeticSingleEnvironmentConstruction ArithmeticWorkerTransportSmallScope.
Module ArithmeticWorkerTransportRoot.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition syntax_limit B:=Add (ArithmeticShiftEnvelopes.limit B) (ArithmeticVariableListBounds.limit B).
Definition worker_limit B:=ArithmeticSingleEnvironmentBounds.limit (syntax_limit B).
Lemma syntax_limit_rename B f : rename_term f (syntax_limit B)=syntax_limit (rename_term f B).
Proof. unfold syntax_limit;cbn [rename_term];rewrite ArithmeticShiftEnvelopes.limit_rename,ArithmeticVariableListBounds.limit_rename;reflexivity. Qed.
Lemma worker_limit_rename B f : rename_term f (worker_limit B)=worker_limit (rename_term f B).
Proof. unfold worker_limit;rewrite ArithmeticSingleEnvironmentBounds.limit_rename,syntax_limit_rename;reflexivity. Qed.
Definition identity_bound G B K n (HN:derives G (Le n B))
 (HC:derives G (Le (ArithmeticVariableListBounds.limit B) K)) : derives G (Le (ArithmeticVariableListBounds.limit n) K).
Proof.
 eapply transitive;[|exact HC].
 unfold ArithmeticVariableListBounds.limit,ArithmeticVariableListBounds.exponent.
 apply ArithmeticExponentLaws.monotone,level_monotone,ArithmeticShiftEnvelopes.monotone;[apply successor_monotone;exact HN|exact HN].
Defined.
Definition construct G B R K S C T H A W U n k t z
 (MR:derives G (model B R (Succ B))) (MS:derives G (model K S (Succ K))) (MT:derives G (model C T (Succ C)))
 (MH:derives G (ArithmeticHereditaryFacts.model K S (Succ K) H (Succ K)))
 (MA:derives G (ArithmeticVariableEnvironmentProgram.model K S (Succ K) A (Succ K)))
 (MU:derives G (ArithmeticHereditaryFacts.model W S (Succ K) U (Succ W)))
 (BK:derives G (Le (ArithmeticShiftEnvelopes.limit B) K))
 (BI:derives G (Le (ArithmeticVariableListBounds.limit B) K))
 (BC:derives G (Le K C)) (BW:derives G (Le (ArithmeticSingleEnvironmentBounds.limit K) W))
 (HK:derives G (Le k n)) (HS:derives G (fact R (Succ B) Scope [n;t]))
 (HZ:derives G (fact T (Succ C) Shift [k;t;z])) :
 derives G (ArithmeticSingleEnvironmentSyntax.certificate W U (Succ n) z).
Proof.
 eapply ArithmeticSingleEnvironmentConstruction.from_identity;[exact MS|exact MH|exact MU|exact BW| |].
 - eapply ArithmeticElementaryIdentityTotality.identity_total;[exact MS|exact MH|exact MA|].
   apply (identity_bound G B K (Succ n) (ArithmeticShiftOutputScope.successor_length G B R n t HS) BI).
 - exact (ArithmeticWorkerTransportSmallScope.recover G B R K S C T n k t z MR MS MT BK BC HK HS HZ).
Defined.
Definition at_limits G B R S C T H A U n k t z
 (MR:derives G (model B R (Succ B))) (MS:derives G (model (syntax_limit B) S (Succ (syntax_limit B))))
 (MT:derives G (model C T (Succ C)))
 (MH:derives G (ArithmeticHereditaryFacts.model (syntax_limit B) S (Succ (syntax_limit B)) H (Succ (syntax_limit B))))
 (MA:derives G (ArithmeticVariableEnvironmentProgram.model (syntax_limit B) S (Succ (syntax_limit B)) A (Succ (syntax_limit B))))
 (MU:derives G (ArithmeticHereditaryFacts.model (worker_limit B) S (Succ (syntax_limit B)) U (Succ (worker_limit B))))
 (BC:derives G (Le (syntax_limit B) C))
 (HK:derives G (Le k n)) (HS:derives G (fact R (Succ B) Scope [n;t]))
 (HZ:derives G (fact T (Succ C) Shift [k;t;z])) :
 derives G (ArithmeticSingleEnvironmentSyntax.certificate (worker_limit B) U (Succ n) z).
Proof.
 eapply construct;[exact MR|exact MS|exact MT|exact MH|exact MA|exact MU|apply extend_right|apply extend_left|exact BC|apply reflexive|exact HK|exact HS|exact HZ].
Defined.
End ArithmeticWorkerTransportRoot.
Print Assumptions ArithmeticWorkerTransportRoot.construct.
Print Assumptions ArithmeticWorkerTransportRoot.at_limits.
