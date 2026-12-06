(** Reindex the grade request and its constructed witness along the argument
    equalities returned by the literal typing clauses. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticHereditaryNormalSetup
 ArithmeticRankStampRequest ArithmeticRankStampWitness.
Module ArithmeticRankStampTransport.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticRankStampRequest.ArithmeticRankStampRequest
 ArithmeticRankStampWitness.ArithmeticRankStampWitness.
Local Abbreviation up:=shift_term.
Local Abbreviation par P:=(rename_parameters S P).
Local Ltac change_slot eq template rule:=
 match type of eq with derives ?G (Eq ?x ?y)=>
 let h:=fresh in pose proof (eq_subst G x y template eq) as h;unfold inst in h;rewrite !rule,!parameters_inst in h;
 cbn [subst_term replace_zero] in h;rewrite !instantiate_shift_term in h;eapply h end.
Definition at_request G P n D T k E U g A B a i b j (N:derives G (Eq n k)) (C:derives G (Eq D E)) (V:derives G (Eq T U))
 (H:derives G (request P n D T g A B a i b j)):derives G (request P k E U g A B a i b j).
Proof.
 change_slot N (request (par P) (Var 0) (up E) (up U) (up g) (up A) (up B) (up a) (up i) (up b) (up j)) request_subst.
 change_slot C (request (par P) (up n) (Var 0) (up U) (up g) (up A) (up B) (up a) (up i) (up b) (up j)) request_subst.
 change_slot V (request (par P) (up n) (up D) (Var 0) (up g) (up A) (up B) (up a) (up i) (up b) (up j)) request_subst. exact H.
Defined.
Definition at_output G P Z n t g k u v (N:derives G (Eq n k)) (T:derives G (Eq t u)) (V:derives G (Eq g v))
 (H:derives G (output P Z n t g)):derives G (output P Z k u v).
Proof.
 change_slot N (output (par P) (up Z) (Var 0) (up u) (up v)) output_sub.
 change_slot T (output (par P) (up Z) (up n) (Var 0) (up v)) output_sub.
 change_slot V (output (par P) (up Z) (up n) (up t) (Var 0)) output_sub. exact H.
Defined.
End ArithmeticRankStampTransport.
Print Assumptions ArithmeticRankStampTransport.at_request.
Print Assumptions ArithmeticRankStampTransport.at_output.
