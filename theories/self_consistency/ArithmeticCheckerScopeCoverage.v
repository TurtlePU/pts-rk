(** Scope and cutoff-renaming computations for every original annotated term. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import StructuralCodes CodeSubstitution ContextLookupCodes
 ElementaryArithmeticSyntax ArithmeticTreeCodes ArithmeticHornProofs ArithmeticCheckerProgram
 ArithmeticCheckerRules ArithmeticCheckerMeaning ArithmeticCheckerRuleSoundness
 ArithmeticCheckerCoverageBase ArithmeticCheckerOperations.
Import ListNotations.
Module ArithmeticCheckerScopeCoverage.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticHornProofs.ArithmeticHornProofs ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerRules.ArithmeticCheckerRules ArithmeticCheckerMeaning.ArithmeticCheckerMeaning
 ArithmeticCheckerRuleSoundness.ArithmeticCheckerRuleSoundness ArithmeticCheckerCoverageBase.ArithmeticCheckerCoverageBase
 ContextLookupCodes.ContextLookupCodes.
Ltac code_values:=values;cbn [encode_term encode_ctx empty_code extend_code sort_code var_code pi_code lam_code app_code];
 repeat first[rewrite enc_pair|rewrite enc_atom];reflexivity.
Ltac guard_values:=cbn [guards make];apply Forall_cons;[|constructor];
 unfold satisfies,constraint_formula;cbn [ArithmeticTraceSyntax.ArithmeticTraceSyntax.functional holds];values.
Theorem scoped_coverage n c:Scoped n c->computes Scope[n;enc c].
Proof.
 intro H;induction H.
 - execute scope_sort [n;enc(encode_nat r);r];try code_values.
   + values;apply derived_cons;[apply natural_coverage|constructor].
 - execute scope_variable [n;enc(encode_nat i);i];try code_values.
   + guard_values;lia.
   + values;apply derived_cons;[apply natural_coverage|constructor].
 - execute(scope_binder TPi)[n;enc A;enc B];try code_values.
   + values;apply derived_cons;[exact IHScoped1|apply derived_cons;[exact IHScoped2|constructor]].
 - execute(scope_binder TLam)[n;enc A;enc b];try code_values.
   + values;apply derived_cons;[exact IHScoped1|apply derived_cons;[exact IHScoped2|constructor]].
 - execute scope_application [n;enc f;enc u];try code_values.
   + values;apply derived_cons;[exact IHScoped1|apply derived_cons;[exact IHScoped2|constructor]].
Qed.
Theorem term_scope_coverage n(t:Term nat n):computes Scope[n;enc(encode_term t)].
Proof. apply scoped_coverage,encoded_scoped. Qed.
Theorem context_coverage n(G:Ctx nat n):computes Context[n;enc(encode_ctx G)].
Proof.
 induction G as[|n G IH A].
 - execute context_empty (@nil nat).
 - execute context_extend [n;enc(encode_ctx G);enc(encode_term A)];try code_values.
   + values;apply derived_cons;[exact IH|apply derived_cons;[apply term_scope_coverage|constructor]].
Qed.

Lemma shift_binder_coverage tag k a b c d:tag=TPi\/tag=TLam->
 computes Shift[k;enc a;enc c]->computes Shift[S k;enc b;enc d]->
 computes Shift[k;enc(Pair(StructuralCodes.Atom tag)(Pair a b));enc(Pair(StructuralCodes.Atom tag)(Pair c d))].
Proof.
 intros HT HA HB;destruct HT as[-> | ->];
 [execute(shift_binder TPi)[k;enc a;enc b;enc c;enc d]|
  execute(shift_binder TLam)[k;enc a;enc b;enc c;enc d]].
 all:try code_values.
 all:values;apply derived_cons;[exact HA|apply derived_cons;[exact HB|constructor]].
Qed.
Theorem shift_coverage n c:Scoped n c->forall k d,
 raw_rename(ArithmeticCheckerOperations.shift_index k)c=Some d->computes Shift[k;enc c;enc d].
Proof.
 intro H;induction H;intros k d E.
 - cbn [sort_code raw_rename]in E;rewrite nat_roundtrip in E;cbn [bind]in E;injection E as<-.
   execute shift_sort [k;enc(encode_nat r);r];try code_values.
   + values;apply derived_cons;[apply natural_coverage|constructor].
 - cbn [var_code raw_rename]in E;rewrite nat_roundtrip in E;cbn [bind]in E;injection E as<-.
   unfold ArithmeticCheckerOperations.shift_index;destruct(i<?k)eqn:EI.
   + execute shift_below [k;enc(encode_nat i);i];try code_values.
     * guard_values;apply Nat.ltb_lt in EI;lia.
     * values;apply derived_cons;[apply natural_coverage|constructor].
   + execute shift_above [k;enc(encode_nat i);i;enc(encode_nat(S i))];try code_values.
     * guard_values;apply Nat.ltb_ge in EI;lia.
     * values;apply derived_cons;[apply natural_coverage|apply derived_cons;[apply natural_coverage|constructor]].
 - cbn [pi_code raw_rename]in E.
   rewrite(ArithmeticCheckerOperations.rename_agreement B _ (ArithmeticCheckerOperations.shift_index(S k)))in E
    by apply ArithmeticCheckerOperations.shift_binder.
   destruct(raw_rename(ArithmeticCheckerOperations.shift_index k)A)as[a|]eqn:EA;[|discriminate].
   destruct(raw_rename(ArithmeticCheckerOperations.shift_index(S k))B)as[b|]eqn:EB;[|discriminate].
   cbn [bind]in E;injection E as<-;apply shift_binder_coverage;[auto|apply IHScoped1,EA|apply IHScoped2,EB].
 - cbn [lam_code raw_rename]in E.
   rewrite(ArithmeticCheckerOperations.rename_agreement b _ (ArithmeticCheckerOperations.shift_index(S k)))in E
    by apply ArithmeticCheckerOperations.shift_binder.
   destruct(raw_rename(ArithmeticCheckerOperations.shift_index k)A)as[a|]eqn:EA;[|discriminate].
   destruct(raw_rename(ArithmeticCheckerOperations.shift_index(S k))b)as[b'|]eqn:EB;[|discriminate].
   cbn [bind]in E;injection E as<-;apply shift_binder_coverage;[auto|apply IHScoped1,EA|apply IHScoped2,EB].
 - cbn [app_code raw_rename]in E.
   destruct(raw_rename(ArithmeticCheckerOperations.shift_index k)f)as[a|]eqn:EA;[|discriminate].
   destruct(raw_rename(ArithmeticCheckerOperations.shift_index k)u)as[b|]eqn:EB;[|discriminate].
   cbn [bind]in E;injection E as<-.
   execute shift_application [k;enc f;enc u;enc a;enc b];try code_values.
   + values;apply derived_cons;[apply IHScoped1,EA|apply derived_cons;[apply IHScoped2,EB|constructor]].
Qed.
End ArithmeticCheckerScopeCoverage.
Print Assumptions ArithmeticCheckerScopeCoverage.shift_coverage.
