(** Soundness of every literal full-source rule clause. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import StructuralCodes CodeSubstitution ContextLookupCodes
 ExplicitRuleCodes ElementaryArithmeticSyntax ArithmeticTreeCodes ArithmeticCheckerProgram
 ArithmeticCheckerRules ArithmeticCheckerMeaning ArithmeticCheckerLeaves ArithmeticCheckerTypedOperations.
Import ListNotations.
Module ArithmeticCheckerRuleSoundness.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticTreeCodes.ArithmeticTreeCodes
 ContextLookupCodes.ContextLookupCodes ExplicitRuleCodes.ExplicitRuleCodes
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerRules.ArithmeticCheckerRules
 ArithmeticCheckerMeaning.ArithmeticCheckerMeaning ArithmeticCheckerLeaves.ArithmeticCheckerLeaves
 ArithmeticCheckerTypedOperations.ArithmeticCheckerTypedOperations.
Lemma enc_pair a b:enc(Pair a b)=pair(enc a)(enc b). Proof. reflexivity. Qed.
Lemma enc_atom t:enc(StructuralCodes.Atom t)=tag_number t. Proof. reflexivity. Qed.
Ltac finish_rule :=
 cbn [encode_instance ExplicitRuleCodes.fields encode_list encode_judgment conclusion premises
   encode_ctx encode_term empty_code extend_code];
 repeat first[rewrite enc_pair|rewrite enc_atom];
 repeat match goal with H:decode_fin _ _ = Some ?i|-context[fin_number ?i]=>rewrite(fin_decode_number _ _ _ H)end;
 repeat match goal with H:Nat.max _ _ = _|-_=>rewrite H end;
 repeat match goal with H:enc ?c = ?x|-context[?x]=>rewrite <-H end;
 reflexivity.
Theorem rule_empty_valid:clause_valid rule_empty.
Proof.
 unfold rule_empty;unfold cj,tj,ej;start;unfold codes in *;fields.
 exists(REmpty );split;[finish_rule|split;finish_rule].
Qed.

Theorem rule_extend_valid:clause_valid rule_extend.
Proof.
 unfold rule_extend;unfold cj,tj,ej;start;unfold codes in *;fields.
 match goal with H:exists G:Ctx nat(v 2),_|-_=>destruct H as[G EG]end.
 match goal with H:exists t:Term nat(v 2),enc(encode_term t)=(v 4)|-_=>destruct H as[A EA]end.
 exists(RExtend G A (v 6));split;[finish_rule|split;finish_rule].
Qed.

Theorem rule_sort_valid:clause_valid rule_sort.
Proof.
 unfold rule_sort;unfold cj,tj,ej;start;unfold codes in *;fields.
 match goal with H:exists G:Ctx nat(v 2),_|-_=>destruct H as[G EG]end.
 exists(RSort G (v 5));split;[finish_rule|split;finish_rule].
Qed.

Theorem rule_variable_valid:clause_valid rule_variable.
Proof.
 unfold rule_variable;unfold cj,tj,ej;start;unfold codes in *;fields.
 match goal with H:exists G:Ctx nat(v 2),_|-_=>destruct H as[G EG]end.
 assert(HI:(v 5)<v 2)by lia.
 destruct(decode_fin_complete(v 2)(v 5) HI)as[i EI].
 assert(EL:enc(encode_term(G!!i))=(v 6)).
 { eapply typed_lookup;[exact EG|exact EI|eassumption]. }
 exists(RVariable G i);split;[finish_rule|split;finish_rule].
Qed.

Theorem rule_product_valid:clause_valid rule_product.
Proof.
 unfold rule_product;unfold cj,tj,ej;start;unfold codes in *;fields.
 match goal with H:exists G:Ctx nat(v 2),_|-_=>destruct H as[G EG]end.
 match goal with H:exists t:Term nat(v 2),enc(encode_term t)=(v 4)|-_=>destruct H as[A EA]end.
 match goal with H:exists t:Term nat(S(v 2)),enc(encode_term t)=(v 5)|-_=>destruct H as[B EB]end.
 exists(RProduct G A B (v 8) (v 9));split;[finish_rule|split;finish_rule].
Qed.

Theorem rule_lambda_valid:clause_valid rule_lambda.
Proof.
 unfold rule_lambda;unfold cj,tj,ej;start;unfold codes in *;fields.
 match goal with H:exists G:Ctx nat(v 2),_|-_=>destruct H as[G EG]end.
 match goal with H:exists t:Term nat(v 2),enc(encode_term t)=(v 4)|-_=>destruct H as[A EA]end.
 match goal with H:exists t:Term nat(S(v 2)),enc(encode_term t)=(v 5)|-_=>destruct H as[B EB]end.
 match goal with H:exists t:Term nat(S(v 2)),enc(encode_term t)=(v 6)|-_=>destruct H as[t Et]end.
 exists(RLambda G A B t (v 9) (v 10));split;[finish_rule|split;finish_rule].
Qed.

Theorem rule_application_valid:clause_valid rule_application.
Proof.
 unfold rule_application;unfold cj,tj,ej;start;unfold codes in *;fields.
 match goal with H:exists G:Ctx nat(v 2),_|-_=>destruct H as[G EG]end.
 match goal with H:exists t:Term nat(v 2),enc(encode_term t)=(v 4)|-_=>destruct H as[A EA]end.
 match goal with H:exists t:Term nat(S(v 2)),enc(encode_term t)=(v 5)|-_=>destruct H as[B EB]end.
 match goal with H:exists t:Term nat(v 2),enc(encode_term t)=(v 6)|-_=>destruct H as[f Ef]end.
 match goal with H:exists t:Term nat(v 2),enc(encode_term t)=(v 7)|-_=>destruct H as[u Eu]end.
 assert(EBsub:enc(encode_term(subst B u))=(v 8)).
 { eapply typed_substitution;[exact Eu|exact EB|eassumption]. }
 exists(RApplication G A B f u);split;[finish_rule|split;finish_rule].
Qed.

Theorem rule_conversion_valid:clause_valid rule_conversion.
Proof.
 unfold rule_conversion;unfold cj,tj,ej;start;unfold codes in *;fields.
 match goal with H:exists G:Ctx nat(v 2),_|-_=>destruct H as[G EG]end.
 match goal with H:exists t:Term nat(v 2),enc(encode_term t)=(v 4)|-_=>destruct H as[t Et]end.
 match goal with H:exists t:Term nat(v 2),enc(encode_term t)=(v 5)|-_=>destruct H as[A EA]end.
 match goal with H:exists t:Term nat(v 2),enc(encode_term t)=(v 6)|-_=>destruct H as[B EB]end.
 exists(RConversion G t A B (v 8));split;[finish_rule|split;finish_rule].
Qed.

Theorem rule_reflexivity_valid:clause_valid rule_reflexivity.
Proof.
 unfold rule_reflexivity;unfold cj,tj,ej;start;unfold codes in *;fields.
 match goal with H:exists G:Ctx nat(v 2),_|-_=>destruct H as[G EG]end.
 match goal with H:exists t:Term nat(v 2),enc(encode_term t)=(v 4)|-_=>destruct H as[t Et]end.
 match goal with H:exists t:Term nat(v 2),enc(encode_term t)=(v 5)|-_=>destruct H as[A EA]end.
 exists(RReflexivity G t A);split;[finish_rule|split;finish_rule].
Qed.

Theorem rule_symmetry_valid:clause_valid rule_symmetry.
Proof.
 unfold rule_symmetry;unfold cj,tj,ej;start;unfold codes in *;fields.
 match goal with H:exists G:Ctx nat(v 2),_|-_=>destruct H as[G EG]end.
 match goal with H:exists t:Term nat(v 2),enc(encode_term t)=(v 4)|-_=>destruct H as[t Et]end.
 match goal with H:exists t:Term nat(v 2),enc(encode_term t)=(v 5)|-_=>destruct H as[u Eu]end.
 match goal with H:exists t:Term nat(v 2),enc(encode_term t)=(v 6)|-_=>destruct H as[A EA]end.
 exists(RSymmetry G t u A);split;[finish_rule|split;finish_rule].
Qed.

Theorem rule_transitivity_valid:clause_valid rule_transitivity.
Proof.
 unfold rule_transitivity;unfold cj,tj,ej;start;unfold codes in *;fields.
 match goal with H:exists G:Ctx nat(v 2),_|-_=>destruct H as[G EG]end.
 match goal with H:exists t:Term nat(v 2),enc(encode_term t)=(v 4)|-_=>destruct H as[t Et]end.
 match goal with H:exists t:Term nat(v 2),enc(encode_term t)=(v 5)|-_=>destruct H as[u Eu]end.
 match goal with H:exists t:Term nat(v 2),enc(encode_term t)=(v 6)|-_=>destruct H as[tv Ev]end.
 match goal with H:exists t:Term nat(v 2),enc(encode_term t)=(v 7)|-_=>destruct H as[A EA]end.
 exists(RTransitivity G t u tv A);split;[finish_rule|split;finish_rule].
Qed.

Theorem rule_beta_valid:clause_valid rule_beta.
Proof.
 unfold rule_beta;unfold cj,tj,ej;start;unfold codes in *;fields.
 match goal with H:exists G:Ctx nat(v 2),_|-_=>destruct H as[G EG]end.
 match goal with H:exists t:Term nat(v 2),enc(encode_term t)=(v 4)|-_=>destruct H as[A EA]end.
 match goal with H:exists t:Term nat(S(v 2)),enc(encode_term t)=(v 5)|-_=>destruct H as[B EB]end.
 match goal with H:exists t:Term nat(S(v 2)),enc(encode_term t)=(v 6)|-_=>destruct H as[t Et]end.
 match goal with H:exists t:Term nat(v 2),enc(encode_term t)=(v 7)|-_=>destruct H as[u Eu]end.
 assert(EBsub:enc(encode_term(subst B u))=(v 12)).
 { eapply typed_substitution;[exact Eu|exact EB|eassumption]. }
 assert(Etsub:enc(encode_term(subst t u))=(v 13)).
 { eapply typed_substitution;[exact Eu|exact Et|eassumption]. }
 exists(RBeta G A B t u (v 10) (v 11));split;[finish_rule|split;finish_rule].
Qed.

Theorem rule_product_equality_valid:clause_valid rule_product_equality.
Proof.
 unfold rule_product_equality;unfold cj,tj,ej;start;unfold codes in *;fields.
 match goal with H:exists G:Ctx nat(v 2),_|-_=>destruct H as[G EG]end.
 match goal with H:exists t:Term nat(v 2),enc(encode_term t)=(v 4)|-_=>destruct H as[A EA]end.
 match goal with H:exists t:Term nat(v 2),enc(encode_term t)=(v 5)|-_=>destruct H as[Ap EAp]end.
 match goal with H:exists t:Term nat(S(v 2)),enc(encode_term t)=(v 6)|-_=>destruct H as[B EB]end.
 match goal with H:exists t:Term nat(S(v 2)),enc(encode_term t)=(v 7)|-_=>destruct H as[Bp EBp]end.
 exists(RProductEquality G A Ap B Bp (v 10) (v 11));split;[finish_rule|split;finish_rule].
Qed.

Theorem rule_lambda_equality_valid:clause_valid rule_lambda_equality.
Proof.
 unfold rule_lambda_equality;unfold cj,tj,ej;start;unfold codes in *;fields.
 match goal with H:exists G:Ctx nat(v 2),_|-_=>destruct H as[G EG]end.
 match goal with H:exists t:Term nat(v 2),enc(encode_term t)=(v 4)|-_=>destruct H as[A EA]end.
 match goal with H:exists t:Term nat(v 2),enc(encode_term t)=(v 5)|-_=>destruct H as[Ap EAp]end.
 match goal with H:exists t:Term nat(S(v 2)),enc(encode_term t)=(v 6)|-_=>destruct H as[B EB]end.
 match goal with H:exists t:Term nat(S(v 2)),enc(encode_term t)=(v 7)|-_=>destruct H as[t Et]end.
 match goal with H:exists t:Term nat(S(v 2)),enc(encode_term t)=(v 8)|-_=>destruct H as[tp Etp]end.
 exists(RLambdaEquality G A Ap B t tp (v 11) (v 12));split;[finish_rule|split;finish_rule].
Qed.

Theorem rule_application_equality_valid:clause_valid rule_application_equality.
Proof.
 unfold rule_application_equality;unfold cj,tj,ej;start;unfold codes in *;fields.
 match goal with H:exists G:Ctx nat(v 2),_|-_=>destruct H as[G EG]end.
 match goal with H:exists t:Term nat(v 2),enc(encode_term t)=(v 4)|-_=>destruct H as[A EA]end.
 match goal with H:exists t:Term nat(S(v 2)),enc(encode_term t)=(v 5)|-_=>destruct H as[B EB]end.
 match goal with H:exists t:Term nat(v 2),enc(encode_term t)=(v 6)|-_=>destruct H as[f Ef]end.
 match goal with H:exists t:Term nat(v 2),enc(encode_term t)=(v 7)|-_=>destruct H as[fp Efp]end.
 match goal with H:exists t:Term nat(v 2),enc(encode_term t)=(v 8)|-_=>destruct H as[u Eu]end.
 match goal with H:exists t:Term nat(v 2),enc(encode_term t)=(v 9)|-_=>destruct H as[up Eup]end.
 assert(EBsub:enc(encode_term(subst B u))=(v 10)).
 { eapply typed_substitution;[exact Eu|exact EB|eassumption]. }
 exists(RApplicationEquality G A B f fp u up);split;[finish_rule|split;finish_rule].
Qed.

Theorem rule_equality_conversion_valid:clause_valid rule_equality_conversion.
Proof.
 unfold rule_equality_conversion;unfold cj,tj,ej;start;unfold codes in *;fields.
 match goal with H:exists G:Ctx nat(v 2),_|-_=>destruct H as[G EG]end.
 match goal with H:exists t:Term nat(v 2),enc(encode_term t)=(v 4)|-_=>destruct H as[t Et]end.
 match goal with H:exists t:Term nat(v 2),enc(encode_term t)=(v 5)|-_=>destruct H as[u Eu]end.
 match goal with H:exists t:Term nat(v 2),enc(encode_term t)=(v 6)|-_=>destruct H as[A EA]end.
 match goal with H:exists t:Term nat(v 2),enc(encode_term t)=(v 7)|-_=>destruct H as[B EB]end.
 exists(REqualityConversion G t u A B (v 9));split;[finish_rule|split;finish_rule].
Qed.
Theorem rule_clauses_valid:List.Forall clause_valid rules.
Proof. unfold rules;repeat constructor;auto using rule_empty_valid, rule_extend_valid, rule_sort_valid, rule_variable_valid, rule_product_valid, rule_lambda_valid, rule_application_valid, rule_conversion_valid, rule_reflexivity_valid, rule_symmetry_valid, rule_transitivity_valid, rule_beta_valid, rule_product_equality_valid, rule_lambda_equality_valid, rule_application_equality_valid, rule_equality_conversion_valid. Qed.
End ArithmeticCheckerRuleSoundness.
Print Assumptions ArithmeticCheckerRuleSoundness.rule_clauses_valid.
