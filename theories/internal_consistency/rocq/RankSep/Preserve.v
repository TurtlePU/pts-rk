(** Any further rank restriction closed under taking members inherits both
    old sentences. The argument works with an arbitrary interval predicate. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From ModelChoice Require Virtual.
From RankExt Require Inherit Law.
From RankSep Require Import Rules Domain Edges Singleton.
Import FirstOrder FunctionalSyntax ListNotations.
Section Extension.
Variable C:Virtual.condition.
Hypothesis include_member:forall H i r a h,r<>32->h<>32->seq C H(named true a h)->seq C H(named false i r)->
 seq C H(member i r a h)->seq C H(named true i r).
Definition observation s:=forall_name s 4 5(iffH(member 4 5 2 3)(member 4 5 0 1)).
Definition cone s:=forall_name s 6 7(imp(member 6 7 0 1)(member 6 7 5 5)).
Definition body s:=andH(member 4 5 2 3)(cone s).
Definition none s:=forall_name s 4 5(no(body s)).
Definition level s:=iffH(member 0 1 3 3)(no(none s)).
Definition identity:=andH(bin Id(Uniform.Language.V 2)(Uniform.Language.V 0))
 (bin Id(Uniform.Language.V 3)(Uniform.Language.V 1)).
Definition ext s:=iffH identity(observation s).
Definition quantified s p:=forall_name s 0 1(forall_name s 2 3 p).
Lemma widen H x h:seq C H(named true x h)->seq C H(named false x h).
Proof. apply left. Qed.
Local Ltac at_name i r s:=apply(useA C _ (named s i r));[apply(take C _ r),(take C _ i);hyp|].
Lemma observations :seq C[observation true;named true 2 3;named true 0 1](observation false).
Proof. intro_all;intro_all;assume;apply hpair;assume.
 - apply(have C _ (named true 4 5));[apply(include_member _ 4 5 2 3);try discriminate;hyp|].
   apply(useA C _ (member 4 5 2 3));[|hyp].
   apply(hleft _ _ _ (imp(member 4 5 0 1)(member 4 5 2 3)));at_name 4 5 true;hyp.
 - apply(have C _ (named true 4 5));[apply(include_member _ 4 5 0 1);try discriminate;hyp|].
   apply(useA C _ (member 4 5 0 1));[|hyp].
   apply(hright _ _ (imp(member 4 5 2 3)(member 4 5 0 1)));at_name 4 5 true;hyp.
Qed.
Lemma narrow_cone :seq C[cone false](cone true).
Proof. intro_all;intro_all;assume;at_name 6 7 false;apply widen;hyp. Qed.
Lemma wide_cone :seq C[cone true;named true 0 1](cone false).
Proof. intro_all;intro_all;assume;assume.
 apply(useA C _ (member 6 7 0 1));[|hyp].
 at_name 6 7 true;apply(include_member _ 6 7 0 1);try discriminate;hyp. Qed.
Lemma none_out :seq C[none true;named true 2 3](none false).
Proof. intro_all;intro_all;assume;assume.
 apply(have C _ (member 4 5 2 3));[apply(hleft _ _ _ (cone false));hyp|].
 apply(have C _ (named true 4 5));[apply(include_member _ 4 5 2 3);try discriminate;hyp|].
 apply(useA C _ (body true));[at_name 4 5 true;hyp|].
 apply hpair;[hyp|]. apply(have C _ (cone false));[apply(hright _ _ (member 4 5 2 3));hyp|inherited narrow_cone].
Qed.
Lemma none_in :seq C[none false;named true 0 1](none true).
Proof. intro_all;intro_all;assume;assume.
 apply(useA C _ (body false));[at_name 4 5 false;apply widen;hyp|].
 apply hpair;[apply(hleft _ _ _ (cone true));hyp|].
 apply(have C _ (cone true));[apply(hright _ _ (member 4 5 2 3));hyp|inherited wide_cone].
Qed.
Lemma specialize P H (law:seq C [](quantified false P)):
 seq C H(named true 0 1)->seq C H(named true 2 3)->seq C H P.
Proof. intros a b;apply(useA _ _(named false 2 3));[apply(take _ _ 3),(take _ _ 2)|apply widen,b].
 apply(useA _ _(named false 0 1));[apply(take _ _ 1),(take _ _ 0);eapply weak;[|exact law];intros _ []|apply widen,a]. Qed.
Theorem hierarchy:seq C[](quantified true(level true)).
Proof. intro_all;intro_all;assume;intro_all;intro_all;assume.
 apply(have C _ (level false));[apply specialize;[exact Inherit.hierarchy|hyp|hyp]|].
 apply hpair;assume.
 - assume;apply(useA C _ (none false));[apply(useA C _ (member 0 1 3 3));[apply(hleft _ _ _ (imp(no(none false))(member 0 1 3 3)));hyp|hyp]|inherited none_out].
 - apply(useA C _ (no(none false)));[apply(hright _ _ (imp(member 0 1 3 3)(no(none false))));hyp|].
   assume;apply(useA C _ (none true));[hyp|inherited none_in].
Qed.
Theorem extensional:seq C[](quantified true(ext true)).
Proof. intro_all;intro_all;assume;intro_all;intro_all;assume.
 apply(have C _ (ext false));[apply specialize;[exact Law.extensional|hyp|hyp]|].
 apply hpair;assume.
 - apply(have C _ (observation false));[apply(useA C _ identity);[apply(hleft _ _ _ (imp(observation false)identity));hyp|hyp]|].
   intro_all;intro_all;assume;at_name 4 5 false;apply widen;hyp.
 - apply(useA C _ (observation false));[apply(hright _ _ (imp identity(observation false)));hyp|inherited observations].
Qed.
End Extension.
Lemma retained H i r a h (rf:r<>32)(hf:h<>32):seq window H(named true a h)->seq window H(named false i r)->
 seq window H(member i r a h)->seq window H(named true i r).
Proof. intros y x row n e;rewrite read_name by exact rf.
 pose proof(y n e)as parent;rewrite read_name in parent by exact hf.
 exact(conjunction_intro _ _ _ _ (x n e)(down _ _ _ (conjunction_right _ _ _ _ parent)
 (conjunction_left _ _ _ _ (conjunction_left _ _ _ _ (row n e))))). Qed.
Print Assumptions hierarchy.
Print Assumptions extensional.
