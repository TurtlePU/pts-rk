(** Failure at the two given names localizes to their feasible covers.
    The descending alternative quantifies internally over each move. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformTarget Require Cut.
From RankSep Require Import Rules Domain Edges Singleton.
From RankMeet Require Import Rows Least Endpoint.
Import FirstOrder FunctionalSyntax ListNotations.
Definition descent:=bounded 4(V 2)(imp(cover 4)(witness 10(V 4)(meet(no(leq 4 10))(cover 10)))).
Definition stuck:=witness 4(V 2)(meet(cover 4)(meet minimum
 (ex 6(meet(digit 6 4)(meet(no(need 6))(no(ex 10 smaller))))))).
Lemma classical_seq C H p:seq C(no p::H)bot->seq C H p.
Proof. intros pr n e;apply classical,implication_intro,pr. Qed.
Lemma descends:seq window[no winner;named true 2 3]descent.
Proof.
 intro_all;assume;assume;apply classical_seq.
 apply(useA _ _ winner);[hyp|apply give,pair;[hyp|apply pair;[hyp|]]].
 intro_all;assume;assume;apply classical_seq.
 apply(useA _ _ (witness 10(V 4)(meet(no(leq 4 10))(cover 10))));[hyp|].
 apply give,pair;[|apply pair;hyp].
 match goal with |-seq _ ?H _=>intros n e;pose(nm:=mem window H (named true 2 3)ltac:(cbn;tauto)_ e);
 pose(fit:=mem window H (leq 4 2)ltac:(cbn;tauto)_ e);pose(ne:=mem window H (no(leq 4 10))ltac:(cbn;tauto)_ e)end.
 rewrite read_name in nm by discriminate.
 pose(g:=Cut.down _ _ _(admitted_good _ _ _ nm)fit).
 eapply disjunction_elim;[exact(Cut.compare_at _ (e 4)(e 10)g)| |];try apply here_rule;
 apply source_ex_falso;eapply implication_elim;[apply under;exact ne|apply here_rule].
Qed.
Definition defect:=meet(digit 6 4)(no(need 6)).
Lemma spurious:seq window[no actual;guard;named true 2 3;named true 0 1](ex 6 defect).
Proof.
 apply classical_seq;apply(useA _ _ actual);[hyp|].
 apply(have window _ collected);[|inherited install].
 apply give,pair;[apply(left _ _ _ (meet(cover 4)minimum));hyp|].
 intro_all;apply pair;assume.
 - apply classical_seq;apply(useA _ _ (ex 6 defect));[hyp|apply give,pair;hyp].
 - match goal with |-seq _ ?H _=>intros n e;pose(g:=mem window H guard ltac:(cbn;tauto)_ e);
   pose(b:=mem window H (need 6)ltac:(cbn;tauto)_ e)end.
   exact(implication_elim _ _ _ _ (all_at window _ e 9 (imp(need 9)(digit 9 4))(e 6)
    (conjunction_left _ _ _ _(conjunction_right _ _ _ _ g)))b).
Qed.
Lemma no_trim:seq window[defect;guard;named true 2 3](no(ex 10 smaller)).
Proof. assume;openw 10 smaller;[hyp|].
 apply(useA _ _(leq 4 10));[apply(left _ _ _ retention),(right _ _(leq 10 4));hyp|].
 apply(useA _ _ (cover 10));[apply(useA _ _ (leq 10 2));[apply(take _ _ 10);
   apply(right _ _(cover 4)),(right _ _(leq 4 2));hyp|]|].
 - match goal with |-seq _ ?H _=>intros n e;pose(nm:=mem window H (named true 2 3)ltac:(cbn;tauto)_ e);
   pose(g:=mem window H guard ltac:(cbn;tauto)_ e);pose(s:=mem window H smaller ltac:(cbn;tauto)_ e)end.
   rewrite read_name in nm by discriminate.
   exact(Cut.below_twice _ (e 2)(e 4)(e 10)(admitted_good _ _ _ nm)(conjunction_left _ _ _ _ g)(conjunction_left _ _ _ _ s)).
 - apply(have window _ (cover 4));[apply(left _ _ _ minimum),(right _ _(leq 4 2));hyp|].
   apply(have window _ (no(need 6)));[apply(right _ _(digit 6 4));hyp|inherited repaired].
Qed.
Lemma blocked:seq window[defect;guard;named true 2 3]stuck.
Proof. apply give,pair;[apply(left _ _ _ (meet(cover 4)minimum));hyp|].
 apply pair;[apply(left _ _ _ minimum),(right _ _(leq 4 2));hyp|].
 apply pair;[apply(right _ _(cover 4)),(right _ _(leq 4 2));hyp|].
 apply give,pair;[apply(left _ _ _ (no(need 6)));hyp|apply pair;[apply(right _ _(digit 6 4));hyp|exact no_trim]].
Qed.
Theorem failure:seq window[no actual;named true 2 3;named true 0 1](union descent stuck).
Proof. apply(cases _ _ winner).
 - openw 4 guard;[hyp|].
   openw 6 defect;[inherited spurious|].
   apply(have window _ stuck);[inherited blocked|intros n e;apply disjunction_right,here_rule].
 - apply(have window _ descent);[inherited descends|intros n e;apply disjunction_left,here_rule].
Qed.
Print Assumptions failure.
