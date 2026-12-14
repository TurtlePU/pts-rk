(** Layout of Request.test: sixteen request slots, seven original typing
    fields, then the fixed walk parameters. *)
From PTSrk.SelfConsistency Require Import ArithmeticFusedSymbolicVectorClock.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptReachOperand Require Guard.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax.
Definition formula:=Guard.at_request (fun i=>Var(23+i)) (fun i=>Var(16+i)) Var.
Lemma small:bounded formula.
Proof. apply Guard.small. Qed.
Lemma literal p x w:ArithmeticFusedSymbolicVectorClock.value 16 formula
 (ArithmeticFusedSymbolicVectorClock.assignment 7 p x) w=Guard.at_request p x w.
Proof. unfold ArithmeticFusedSymbolicVectorClock.value,formula;rewrite Guard.sub;reflexivity. Qed.
Print Assumptions literal.
