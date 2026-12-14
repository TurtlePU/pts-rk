(** Coverage of all sixteen full-source instances by the literal program. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import StructuralCodes CodeSubstitution ContextLookupCodes
 ExplicitRuleCodes ElementaryArithmeticSyntax ArithmeticTreeCodes ArithmeticHornProofs ArithmeticCheckerProgram
 ArithmeticCheckerRules ArithmeticCheckerMeaning ArithmeticCheckerRuleSoundness ArithmeticCheckerCoverageBase
 ArithmeticCheckerScopeCoverage ArithmeticCheckerSubstitutionCoverage.
Import ListNotations.
Module ArithmeticCheckerRuleCoverage.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticHornProofs.ArithmeticHornProofs ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerRules.ArithmeticCheckerRules ArithmeticCheckerMeaning.ArithmeticCheckerMeaning
 ArithmeticCheckerRuleSoundness.ArithmeticCheckerRuleSoundness ArithmeticCheckerCoverageBase.ArithmeticCheckerCoverageBase
 ArithmeticCheckerScopeCoverage.ArithmeticCheckerScopeCoverage
 ArithmeticCheckerSubstitutionCoverage.ArithmeticCheckerSubstitutionCoverage
 ContextLookupCodes.ContextLookupCodes ExplicitRuleCodes.ExplicitRuleCodes.
Ltac instance_values:=
 cbn [encode_instance ExplicitRuleCodes.fields encode_list encode_judgment conclusion premises
   encode_ctx encode_term empty_code extend_code];
 repeat first[rewrite enc_pair|rewrite enc_atom];reflexivity.
Ltac body_coverage:=repeat (apply derived_cons;[
 match goal with
 | |-derived _ (call Natural _)=>apply natural_coverage
 | |-derived _ (call Context _)=>apply context_coverage
 | |-derived _ (call Scope _)=>apply term_scope_coverage
 | |-derived _ (call Substitute _)=>apply typed_substitution_coverage
 | |-derived _ (call Lookup _)=>apply lookup_coverage
 | |-derived _ (call Maximum _)=>apply maximum_coverage
 end|]);constructor.
Theorem rule_coverage r:computes Rule[enc(encode_instance r);enc(encode_judgment(conclusion r));
 enc(encode_list(map encode_judgment(premises r)))].
Proof.
 destruct r as[|n G A a|n G i|n G i|n G A B a b|n G A B t a b|n G A B f u|n G t A B a|n G t A|n G t u A|n G t u v A|n G A B t u a b|n G A Ap B Bp a b|n G A Ap B t tp a b|n G A B f fp u up|n G t u A B a].
 - unfold computes;eapply clause_result with(c:=rule_empty)(v:=valuation[0;0;0;0]).
   + member.
   + unfold rule_empty;values;instance_values.
   + constructor.
   + unfold rule_empty;values;body_coverage.
 - unfold computes;eapply clause_result with(c:=rule_extend)(v:=valuation[enc(encode_nat n);enc(encode_ctx G);n;enc(encode_nat(S n));enc(encode_term A);enc(encode_nat a);a]).
   + member.
   + unfold rule_extend;values;instance_values.
   + constructor.
   + unfold rule_extend;values;body_coverage.
 - unfold computes;eapply clause_result with(c:=rule_sort)(v:=valuation[enc(encode_nat n);enc(encode_ctx G);n;enc(encode_nat(S n));enc(encode_nat i);i]).
   + member.
   + unfold rule_sort;values;instance_values.
   + constructor.
   + unfold rule_sort;values;body_coverage.
 - unfold computes;eapply clause_result with(c:=rule_variable)(v:=valuation[enc(encode_nat n);enc(encode_ctx G);n;enc(encode_nat(S n));enc(encode_nat(fin_number i));fin_number i;enc(encode_term(G!!i))]).
   + member.
   + unfold rule_variable;values;instance_values.
   + unfold rule_variable;guard_values;pose proof(fin_number_bound i);lia.
   + unfold rule_variable;values;body_coverage.
 - unfold computes;eapply clause_result with(c:=rule_product)(v:=valuation[enc(encode_nat n);enc(encode_ctx G);n;enc(encode_nat(S n));enc(encode_term A);enc(encode_term B);enc(encode_nat a);enc(encode_nat b);a;b;Nat.max(S a)b;enc(encode_nat(Nat.max(S a)b))]).
   + member.
   + unfold rule_product;values;instance_values.
   + constructor.
   + unfold rule_product;values;body_coverage.
 - unfold computes;eapply clause_result with(c:=rule_lambda)(v:=valuation[enc(encode_nat n);enc(encode_ctx G);n;enc(encode_nat(S n));enc(encode_term A);enc(encode_term B);enc(encode_term t);enc(encode_nat a);enc(encode_nat b);a;b]).
   + member.
   + unfold rule_lambda;values;instance_values.
   + constructor.
   + unfold rule_lambda;values;body_coverage.
 - unfold computes;eapply clause_result with(c:=rule_application)(v:=valuation[enc(encode_nat n);enc(encode_ctx G);n;enc(encode_nat(S n));enc(encode_term A);enc(encode_term B);enc(encode_term f);enc(encode_term u);enc(encode_term(subst B u))]).
   + member.
   + unfold rule_application;values;instance_values.
   + constructor.
   + unfold rule_application;values;body_coverage.
 - unfold computes;eapply clause_result with(c:=rule_conversion)(v:=valuation[enc(encode_nat n);enc(encode_ctx G);n;enc(encode_nat(S n));enc(encode_term t);enc(encode_term A);enc(encode_term B);enc(encode_nat a);a]).
   + member.
   + unfold rule_conversion;values;instance_values.
   + constructor.
   + unfold rule_conversion;values;body_coverage.
 - unfold computes;eapply clause_result with(c:=rule_reflexivity)(v:=valuation[enc(encode_nat n);enc(encode_ctx G);n;enc(encode_nat(S n));enc(encode_term t);enc(encode_term A)]).
   + member.
   + unfold rule_reflexivity;values;instance_values.
   + constructor.
   + unfold rule_reflexivity;values;body_coverage.
 - unfold computes;eapply clause_result with(c:=rule_symmetry)(v:=valuation[enc(encode_nat n);enc(encode_ctx G);n;enc(encode_nat(S n));enc(encode_term t);enc(encode_term u);enc(encode_term A)]).
   + member.
   + unfold rule_symmetry;values;instance_values.
   + constructor.
   + unfold rule_symmetry;values;body_coverage.
 - unfold computes;eapply clause_result with(c:=rule_transitivity)(v:=valuation[enc(encode_nat n);enc(encode_ctx G);n;enc(encode_nat(S n));enc(encode_term t);enc(encode_term u);enc(encode_term v);enc(encode_term A)]).
   + member.
   + unfold rule_transitivity;values;instance_values.
   + constructor.
   + unfold rule_transitivity;values;body_coverage.
 - unfold computes;eapply clause_result with(c:=rule_beta)(v:=valuation[enc(encode_nat n);enc(encode_ctx G);n;enc(encode_nat(S n));enc(encode_term A);enc(encode_term B);enc(encode_term t);enc(encode_term u);enc(encode_nat a);enc(encode_nat b);a;b;enc(encode_term(subst B u));enc(encode_term(subst t u))]).
   + member.
   + unfold rule_beta;values;instance_values.
   + constructor.
   + unfold rule_beta;values;body_coverage.
 - unfold computes;eapply clause_result with(c:=rule_product_equality)(v:=valuation[enc(encode_nat n);enc(encode_ctx G);n;enc(encode_nat(S n));enc(encode_term A);enc(encode_term Ap);enc(encode_term B);enc(encode_term Bp);enc(encode_nat a);enc(encode_nat b);a;b;Nat.max(S a)b;enc(encode_nat(Nat.max(S a)b))]).
   + member.
   + unfold rule_product_equality;values;instance_values.
   + constructor.
   + unfold rule_product_equality;values;body_coverage.
 - unfold computes;eapply clause_result with(c:=rule_lambda_equality)(v:=valuation[enc(encode_nat n);enc(encode_ctx G);n;enc(encode_nat(S n));enc(encode_term A);enc(encode_term Ap);enc(encode_term B);enc(encode_term t);enc(encode_term tp);enc(encode_nat a);enc(encode_nat b);a;b]).
   + member.
   + unfold rule_lambda_equality;values;instance_values.
   + constructor.
   + unfold rule_lambda_equality;values;body_coverage.
 - unfold computes;eapply clause_result with(c:=rule_application_equality)(v:=valuation[enc(encode_nat n);enc(encode_ctx G);n;enc(encode_nat(S n));enc(encode_term A);enc(encode_term B);enc(encode_term f);enc(encode_term fp);enc(encode_term u);enc(encode_term up);enc(encode_term(subst B u))]).
   + member.
   + unfold rule_application_equality;values;instance_values.
   + constructor.
   + unfold rule_application_equality;values;body_coverage.
 - unfold computes;eapply clause_result with(c:=rule_equality_conversion)(v:=valuation[enc(encode_nat n);enc(encode_ctx G);n;enc(encode_nat(S n));enc(encode_term t);enc(encode_term u);enc(encode_term A);enc(encode_term B);enc(encode_nat a);a]).
   + member.
   + unfold rule_equality_conversion;values;instance_values.
   + constructor.
   + unfold rule_equality_conversion;values;body_coverage.
Qed.
End ArithmeticCheckerRuleCoverage.
Print Assumptions ArithmeticCheckerRuleCoverage.rule_coverage.
