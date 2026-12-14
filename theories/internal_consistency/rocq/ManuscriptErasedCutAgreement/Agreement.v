(** Instantiate the original equality induction's exact beta premise with
    the allocated six-Code substitution theorem at cutoff zero. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerFacts
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds.
From ManuscriptArithmeticTyping Require TypingViews ErasureFunctionViews.
From ManuscriptFixedSubstitute Require Endpoint Prices.
From ManuscriptUntaggedEquality Require ErasedCut BetaStep OriginalCases OriginalEquality.
From ManuscriptErasureSubstitute Require AnswerViews.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Theorem agrees:ErasedCut.agrees.
Proof.
 intros G W R V H U P n u b y w a r l base src small full arg body last candidate.
 eapply(Endpoint.construct G(Add V W)V H W R n Zero u w b a y(Eq l r)
  (ArithmeticAdditionCancellation.extend_right _ _ _)(ArithmeticDigitBounds.extend_left _ _ _)base src(ArithmeticOrderDeductions.zero _ _)arg body full).
 intros J f T K j mv raw six bound written coded.
 pose proof(mv _ base)as b0;pose proof(mv _ small)as rm;rewrite model_rename in b0,rm.
 pose proof(mv _ src)as s0;rewrite TypingViews.model_ren in s0.
 pose proof(mv _ last)as lc;pose proof(mv _ candidate)as sub;rewrite fact_rename in lc,sub.
 exact(ErasedCut.from_witness _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b0 s0 rm raw raw six lc sub written coded).
Qed.
Definition beta:OriginalCases.beta:=BetaStep.funded(ErasedCut.at_stage agrees).
Definition at_digit:=OriginalEquality.at_digit beta.
Definition from_frame:=OriginalEquality.from_frame beta.
Print Assumptions agrees.
Print Assumptions beta.
Print Assumptions at_digit.
Print Assumptions from_frame.
