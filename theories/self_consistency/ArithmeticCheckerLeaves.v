(** Clause soundness for numbers, annotated scope and literal contexts. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia PArith.Pnat NArith.NArith.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import StructuralCodes CodeSubstitution ContextLookupCodes
 ElementaryArithmeticSyntax ArithmeticTreeCodes ArithmeticHornProofs
 ArithmeticCheckerProgram ArithmeticCheckerMeaning.
Import ListNotations.
Module ArithmeticCheckerLeaves.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticHornProofs.ArithmeticHornProofs ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerMeaning.ArithmeticCheckerMeaning ContextLookupCodes.ContextLookupCodes.
Ltac fields :=
 repeat match goal with H:Forall _ (_::_) |- _=>inversion H;clear H;subst end;
 repeat rewrite invoke_value in *;
 repeat rewrite correct_call in *;
 cbn [map meaning] in *;
 unfold binary,unary,atom,nc in *;
 repeat first[progress rewrite pair_value in *|progress rewrite numeral_value in *|progress rewrite literal_value in *];
 cbn [map term_value] in *;
 repeat match goal with H:Forall _ [] |- _=>clear H end;
 cbn [satisfies constraint_formula ArithmeticTraceSyntax.ArithmeticTraceSyntax.functional holds term_value] in *.
Ltac start := apply correct_constructor;intros v HG HP;fields.

Theorem positive_one_valid:clause_valid positive_one.
Proof. unfold positive_one;start;exists xH;split;reflexivity. Qed.
Theorem positive_even_valid:clause_valid positive_even.
Proof.
 unfold positive_even;start;match goal with H:exists p,_ |- _=>destruct H as[p[Hc Hn]]end.
 exists(xO p);split;[cbn [encode_positive enc ArithmeticTreeCodes.encode];rewrite Hc;reflexivity|
 rewrite Pos2Nat.inj_xO,Hn;lia].
Qed.
Theorem positive_odd_valid:clause_valid positive_odd.
Proof.
 unfold positive_odd;start;match goal with H:exists p,_ |- _=>destruct H as[p[Hc Hn]]end.
 exists(xI p);split;[cbn [encode_positive enc ArithmeticTreeCodes.encode];rewrite Hc;reflexivity|
 rewrite Pos2Nat.inj_xI,Hn;lia].
Qed.
Theorem natural_zero_valid:clause_valid natural_zero.
Proof. unfold natural_zero;start;reflexivity. Qed.
Theorem natural_positive_valid:clause_valid natural_positive.
Proof.
 unfold natural_positive;start;match goal with H:exists p,_ |- _=>destruct H as[p[Hc <-]]end.
 change(enc(encode_nat(N.to_nat(Npos p)))=v 0).
 unfold encode_nat;rewrite N2Nat.id;exact Hc.
Qed.
Theorem scope_sort_valid:clause_valid scope_sort.
Proof.
 unfold scope_sort;start;exists(𝓤(v 2));cbn [encode_term enc ArithmeticTreeCodes.encode];
 match goal with H:enc(encode_nat _) = _|-_=>rewrite H end;reflexivity.
Qed.
Theorem scope_variable_valid:clause_valid scope_variable.
Proof.
 unfold scope_variable;start.
 assert(HI:v 2<v 0)by lia;destruct(decode_fin_complete(v 0)(v 2)HI)as[i EI].
 exists(Syntax.var i);cbn [encode_term enc ArithmeticTreeCodes.encode].
 rewrite(fin_decode_number _ _ _ EI);match goal with H:enc(encode_nat _)=_|-_=>rewrite H end;reflexivity.
Qed.
Theorem scope_pi_valid:clause_valid(scope_binder TPi).
Proof.
 unfold scope_binder;start.
 match goal with H:exists t:Term nat(v 0),_ |- _=>destruct H as[A HA]end;
 match goal with H:exists t:Term nat(S(v 0)),_ |- _=>destruct H as[B HB]end.
 exists(Π A B);cbn [encode_term enc ArithmeticTreeCodes.encode];rewrite HA,HB;reflexivity.
Qed.
Theorem scope_lambda_valid:clause_valid(scope_binder TLam).
Proof.
 unfold scope_binder;start.
 match goal with H:exists t:Term nat(v 0),_ |- _=>destruct H as[A HA]end;
 match goal with H:exists t:Term nat(S(v 0)),_ |- _=>destruct H as[B HB]end.
 exists(Syntax.lam A B);cbn [encode_term enc ArithmeticTreeCodes.encode];rewrite HA,HB;reflexivity.
Qed.
Theorem scope_application_valid:clause_valid scope_application.
Proof.
 unfold scope_application;start.
 match goal with H:exists t:Term nat(v 0),enc(encode_term t)=v 1|-_=>destruct H as[A HA]end.
 match goal with H:exists t:Term nat(v 0),enc(encode_term t)=v 2|-_=>destruct H as[B HB]end.
 exists(Syntax.app A B);cbn [encode_term enc ArithmeticTreeCodes.encode];rewrite HA,HB;reflexivity.
Qed.
Theorem context_empty_valid:clause_valid context_empty.
Proof. unfold context_empty;start;exists ε;reflexivity. Qed.
Theorem context_extend_valid:clause_valid context_extend.
Proof.
 unfold context_extend;start.
 match goal with H:exists G:Ctx nat(v 0),_ |- _=>destruct H as[G HG]end;
 match goal with H:exists t:Term nat(v 0),_ |- _=>destruct H as[A HA]end.
 exists(G & A);cbn [encode_ctx extend_code enc ArithmeticTreeCodes.encode];rewrite HG,HA;reflexivity.
Qed.
End ArithmeticCheckerLeaves.
Print Assumptions ArithmeticCheckerLeaves.scope_variable_valid.
Print Assumptions ArithmeticCheckerLeaves.context_extend_valid.
