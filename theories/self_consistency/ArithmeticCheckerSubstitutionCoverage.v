(** Coverage of capture-avoiding substitution, with annotation and binder
    lifting computations explicitly present in the arithmetic program. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import StructuralCodes CodeSubstitution ContextLookupCodes
 ElementaryArithmeticSyntax ArithmeticTreeCodes ArithmeticHornProofs ArithmeticCheckerProgram
 ArithmeticCheckerRules ArithmeticCheckerMeaning ArithmeticCheckerRuleSoundness
 ArithmeticCheckerCoverageBase ArithmeticCheckerScopeCoverage ArithmeticCheckerOperations.
Import ListNotations.
Module ArithmeticCheckerSubstitutionCoverage.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticHornProofs.ArithmeticHornProofs ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerRules.ArithmeticCheckerRules ArithmeticCheckerMeaning.ArithmeticCheckerMeaning
 ArithmeticCheckerRuleSoundness.ArithmeticCheckerRuleSoundness ArithmeticCheckerCoverageBase.ArithmeticCheckerCoverageBase
 ArithmeticCheckerScopeCoverage.ArithmeticCheckerScopeCoverage ContextLookupCodes.ContextLookupCodes.

Lemma subst_binder_coverage tag k u u' a b c d:tag=TPi\/tag=TLam->
 computes Shift[0;enc u;enc u']->computes Substitute[k;enc u;enc a;enc c]->
 computes Substitute[S k;enc u';enc b;enc d]->
 computes Substitute[k;enc u;enc(Pair(StructuralCodes.Atom tag)(Pair a b));enc(Pair(StructuralCodes.Atom tag)(Pair c d))].
Proof.
 intros HT HU HA HB;destruct HT as[-> | ->];
 [execute(subst_binder TPi)[k;enc u;enc a;enc b;enc c;enc d;enc u']|
  execute(subst_binder TLam)[k;enc u;enc a;enc b;enc c;enc d;enc u']].
 all:try code_values.
 all:values;apply derived_cons;[exact HU|apply derived_cons;[exact HA|apply derived_cons;[exact HB|constructor]]].
Qed.
Theorem substitution_coverage m c:Scoped m c->forall n u,Scoped n u->forall k d,
 raw_replace(ArithmeticCheckerOperations.replacement k u)c=Some d->
 computes Substitute[k;enc u;enc c;enc d].
Proof.
 intro H;induction H as[n r|n i Hi|n A B HA IHScoped1 HB IHScoped2|
   n A b HA IHScoped1 Hb IHScoped2|n f u0 Hf IHScoped1 Hu0 IHScoped2];intros m u Hu k d E.
 - cbn [sort_code raw_replace]in E;rewrite nat_roundtrip in E;cbn [bind]in E;injection E as<-.
   execute subst_sort [k;enc u;enc(encode_nat r);r];try code_values.
   values;apply derived_cons;[apply code_coverage|apply derived_cons;[apply natural_coverage|constructor]].
 - cbn [var_code raw_replace]in E;rewrite nat_roundtrip in E;cbn [bind]in E.
   unfold ArithmeticCheckerOperations.replacement in E;destruct(i<?k)eqn:EL.
   + injection E as<-;execute subst_below [k;enc u;enc(encode_nat i);i];try code_values.
     * guard_values;apply Nat.ltb_lt in EL;lia.
     * values;apply derived_cons;[apply code_coverage|apply derived_cons;[apply natural_coverage|constructor]].
   + destruct(i=?k)eqn:EE.
     * apply Nat.eqb_eq in EE;subst i;injection E as<-.
       execute subst_selected [k;enc u;enc(encode_nat k)];try code_values.
       values;apply derived_cons;[apply code_coverage|apply derived_cons;[apply natural_coverage|constructor]].
     * apply Nat.ltb_ge in EL;apply Nat.eqb_neq in EE;destruct i as[|i];[lia|].
       cbn [Nat.pred]in E;injection E as<-.
       execute subst_above [k;enc u;enc(encode_nat(S i));enc(encode_nat i);i];try code_values.
       -- guard_values;lia.
       -- values;apply derived_cons;[apply code_coverage|apply derived_cons;[apply natural_coverage|apply derived_cons;[apply natural_coverage|constructor]]].
 - destruct(raw_rename_scoped m u Hu(S m)S ltac:(unfold renaming_scoped;intros;lia))as[u'[EU Hu']].
   cbn [pi_code raw_replace]in E.
   rewrite(ArithmeticCheckerOperations.replace_agreement B _ (ArithmeticCheckerOperations.replacement(S k)u'))in E
    by(apply ArithmeticCheckerOperations.replacement_binder;exact EU).
   destruct(raw_replace(ArithmeticCheckerOperations.replacement k u)A)as[a|]eqn:EA;[|discriminate].
   destruct(raw_replace(ArithmeticCheckerOperations.replacement(S k)u')B)as[b|]eqn:EB;[|discriminate].
   cbn [bind]in E;injection E as<-;apply subst_binder_coverage with u';[auto| | |].
   + eapply shift_coverage;[exact Hu|exact EU].
   + eapply IHScoped1;eassumption.
   + eapply IHScoped2;eassumption.
 - destruct(raw_rename_scoped m u Hu(S m)S ltac:(unfold renaming_scoped;intros;lia))as[u'[EU Hu']].
   cbn [lam_code raw_replace]in E.
   rewrite(ArithmeticCheckerOperations.replace_agreement b _ (ArithmeticCheckerOperations.replacement(S k)u'))in E
    by(apply ArithmeticCheckerOperations.replacement_binder;exact EU).
   destruct(raw_replace(ArithmeticCheckerOperations.replacement k u)A)as[a|]eqn:EA;[|discriminate].
   destruct(raw_replace(ArithmeticCheckerOperations.replacement(S k)u')b)as[b'|]eqn:EB;[|discriminate].
   cbn [bind]in E;injection E as<-;apply subst_binder_coverage with u';[auto| | |].
   + eapply shift_coverage;[exact Hu|exact EU].
   + eapply IHScoped1;eassumption.
   + eapply IHScoped2;eassumption.
 - cbn [app_code raw_replace]in E.
   destruct(raw_replace(ArithmeticCheckerOperations.replacement k u)f)as[a|]eqn:EA;[|discriminate].
   destruct(raw_replace(ArithmeticCheckerOperations.replacement k u)u0)as[b|]eqn:EB;[|discriminate].
   cbn [bind]in E;injection E as<-.
   execute subst_application [k;enc u;enc f;enc u0;enc a;enc b];try code_values.
   values;apply derived_cons;[eapply IHScoped1;eassumption|apply derived_cons;[eapply IHScoped2;eassumption|constructor]].
Qed.
Theorem typed_substitution_coverage n(B:Term nat(S n))(u:Term nat n):
 computes Substitute[0;enc(encode_term u);enc(encode_term B);enc(encode_term(subst B u))].
Proof.
 eapply substitution_coverage;[apply encoded_scoped|apply encoded_scoped|].
 rewrite(ArithmeticCheckerOperations.replace_agreement(encode_term B)_(substitution_environment(encode_term u)))
  by apply ArithmeticCheckerOperations.replacement_zero.
 apply raw_subst_encode.
Qed.
Theorem lookup_coverage n(G:Ctx nat n)(i:Fin n):
 computes Lookup[enc(encode_ctx G);fin_number i;enc(encode_term(G!!i))].
Proof.
 revert i;induction G;intro i;[dependent elimination i|].
 dependent elimination i;cbn [fin_number index ctx_top ctx_pred fin_match].
 - execute lookup_zero [enc(encode_ctx G);enc(encode_term t);enc(encode_term(shift t))];try code_values.
   values;apply derived_cons;[apply code_coverage|apply derived_cons;[eapply shift_coverage;[apply encoded_scoped|apply raw_shift_encode]|constructor]].
 - match goal with j:Fin _|-_=>rename j into i end.
   execute lookup_successor [enc(encode_ctx G);enc(encode_term t);fin_number i;enc(encode_term(G!!i));enc(encode_term(shift(G!!i)))];try code_values.
   values;apply derived_cons;[apply code_coverage|apply derived_cons;[apply IHG|apply derived_cons;[eapply shift_coverage;[apply encoded_scoped|apply raw_shift_encode]|constructor]]].
Qed.
Theorem maximum_coverage a b:computes Maximum[a;b;Nat.max a b].
Proof.
 destruct(Nat.le_ge_cases a b)as[H|H].
 - rewrite Nat.max_r by exact H;execute maximum_right [a;b];guard_values;exact H.
 - rewrite Nat.max_l by exact H;execute maximum_left [a;b];guard_values;exact H.
Qed.
End ArithmeticCheckerSubstitutionCoverage.
Print Assumptions ArithmeticCheckerSubstitutionCoverage.typed_substitution_coverage.
Print Assumptions ArithmeticCheckerSubstitutionCoverage.lookup_coverage.
