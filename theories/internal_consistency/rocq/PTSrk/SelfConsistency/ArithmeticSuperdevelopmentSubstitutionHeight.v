(** A fixed tower charge for the original raw interchange checker used at
    every computed-head contraction of one substitution square. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticSubstitutionInterchangeModelBounds ArithmeticRawSubstitutionModelSyntax ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticSubstitutionTransportCarrier ArithmeticInterchangeCarrier.
Module ArithmeticSuperdevelopmentSubstitutionHeight.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Lemma scope_height:height (ArithmeticScopeCarrier.scope_limit (Var 0))=54.
Proof. vm_compute;reflexivity. Qed.
Lemma raw_height:height (ArithmeticRawSubstitutionModelSyntax.target (Var 0))=94.
Proof. vm_compute;reflexivity. Qed.
Lemma shift_height:height (ArithmeticShiftEnvelopes.limit (Var 0))=33.
Proof. vm_compute;reflexivity. Qed.
Lemma transport_height:height (ArithmeticSubstitutionTransportCarrier.limit (Var 0))=74.
Proof. vm_compute;reflexivity. Qed.
Local Ltac estimate G C op h act:=let H:=fresh in
 pose proof (expression_bound (op (Var 0)) G (fun _=>C) C (fun _=>reflexive G C)) as H;rewrite act,h in H;exact H.
Definition scope G C:derives G (Le (ArithmeticScopeCarrier.scope_limit C) (iterate 54 C)).
Proof. estimate G C ArithmeticScopeCarrier.scope_limit scope_height ArithmeticScopeCarrier.scope_limit_subst. Defined.
Definition raw G C:derives G (Le (ArithmeticRawSubstitutionModelSyntax.target C) (iterate 94 C)).
Proof. estimate G C ArithmeticRawSubstitutionModelSyntax.target raw_height ArithmeticRawSubstitutionModelSyntax.target_subst. Defined.
Definition shift G C:derives G (Le (ArithmeticShiftEnvelopes.limit C) (iterate 33 C)).
Proof. estimate G C ArithmeticShiftEnvelopes.limit shift_height ArithmeticShiftEnvelopes.limit_subst. Defined.
Definition transport G C:derives G (Le (ArithmeticSubstitutionTransportCarrier.limit C) (iterate 74 C)).
Proof. estimate G C ArithmeticSubstitutionTransportCarrier.limit transport_height ArithmeticSubstitutionTransportCarrier.limit_subst. Defined.
Local Abbreviation input:=ArithmeticSubstitutionInterchangeModelBounds.inputs.
Local Abbreviation compact:=ArithmeticSubstitutionInterchangeModelBounds.compact.
Local Abbreviation lift_scopes:=ArithmeticSubstitutionInterchangeModelBounds.lift_scopes.
Local Abbreviation lifts:=ArithmeticSubstitutionInterchangeModelBounds.lifts.
Local Abbreviation output:=ArithmeticSubstitutionInterchangeModelBounds.output.
Local Opaque iterate.
Definition intermediate G C:derives G (Le (lift_scopes C) (iterate 202 C)).
Proof.
 rewrite (iterate_add 54 148),(iterate_add 94 54);eapply transitive;[apply scope|apply monotone];
 eapply transitive;[apply raw|apply monotone,scope].
Defined.
Theorem interchange G C:derives G (Le (output C) (iterate 311 C)).
Proof.
 rewrite (iterate_add 2 309);apply sum_bound.
 - eapply transitive;[apply raw|];eapply transitive;[apply monotone,intermediate|];rewrite <-(iterate_add 94 202);apply height_monotone;lia.
 - rewrite (iterate_add 74 235),(iterate_add 33 202);eapply transitive;[apply transport|apply monotone];eapply transitive;[apply shift|apply monotone,intermediate].
Qed.
End ArithmeticSuperdevelopmentSubstitutionHeight.
Print Assumptions ArithmeticSuperdevelopmentSubstitutionHeight.interchange.
