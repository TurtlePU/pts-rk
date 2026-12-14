(** Add one oldest variable. The source terms, endpoint codes and signed
    certificates are reused literally at the incremented depth. *)
From Stdlib Require Import List.
From ManuscriptProbeDepth Require Export DepthInduction.
From ManuscriptArithmeticTyping Require TypingProgram.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Section Receiver.
Variables (G:list formula)(V H W R T S U P:term).
Hypothesis src:derives G(TypingProgram.model V R(Succ W)H).
Hypothesis raw:derives G(model W R(Succ W)).
Hypothesis dest_raw:derives G(model U P(Succ U)).
Hypothesis dest:derives G(TypingProgram.model T P(Succ U)S).
Hypothesis raw_room:derives G(Le(width W)U).
Hypothesis six_room:derives G(Le(width V)T).
Local Definition tables:derives G(setup(params V H W R T S U P)).
Proof. repeat first[assumption|apply and_intro]. Qed.
Theorem code n t y (D:derives G(fact H(Succ V)Code[n;t;y])):
 derives G(fact S(Succ T)Code[Succ n;t;y]).
Proof. exact(run G true false _ n t y Zero tables D). Qed.
Theorem step n c x y (D:derives G(fact H(Succ V)Context[n;c;x;y])):
 derives G(fact S(Succ T)Context[Succ n;c;x;y]).
Proof. exact(run G false false _ n c x y tables D). Qed.
Theorem signed n c x y (D:derives G(fact H(Succ V)Tree[n;c;x;y])):
 derives G(fact S(Succ T)Tree[Succ n;c;x;y]).
Proof. exact(run G false true _ n c x y tables D). Qed.
End Receiver.
Print Assumptions code.
Print Assumptions step.
Print Assumptions signed.
