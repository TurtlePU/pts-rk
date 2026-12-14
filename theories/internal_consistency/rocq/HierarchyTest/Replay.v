(** Replay HV(x,V(x)) followed by generalization. In the subset subformula
    the separating element is the actual V(z) of the existential witness. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Hilbert Theories.
From Uniform Require Selector.
From UniformReadback Require Boundary.
From UniformLogic Require Branch.
From UniformEmpty Require Carrier Deduction.
From UniformTest Require Hierarchy.
From HierarchyTest Require Graphs Language.
Import ListNotations FirstOrder FunctionalSyntax Language.
Local Abbreviation v i := (L.V i).
Local Definition subset_at :=
 all 4 (all 5 (arrow (accepts (v 4) (v 5))
  (arrow (entry (v 4) (v 5) (v 1) (v 1)) (entry (v 4) (v 5) (v 3) (v 3))))).
Local Definition rhs := notp (all 2 (all 3 (arrow (accepts (v 2) (v 3))
 (notp (andp (entry (v 2) (v 3) (v 0) (v 1)) subset_at))))).
Local Definition lhs := entry (v 1) (v 1) (v 1) (v 1).
Local Definition test := andp (arrow lhs rhs) (arrow rhs lhs).
Lemma literal : translate 0 origin Hierarchy.claim =
 all 0 (all 1 (arrow (accepts (v 0) (v 1)) test)).
Proof. reflexivity. Qed.

Local Lemma split_negative_and {n} G (p q : formula n) :
 derives G (neg (implication p (neg q))) -> derives G p /\ derives G q.
Proof.
 intro c; split;apply classical,implication_intro;
 eapply implication_elim;[apply Branch.under;exact c| |apply Branch.under;exact c|].
 - apply implication_intro,implication_intro. eapply implication_elim;
   [apply Branch.under,Branch.under,Branch.here|apply Branch.under,Branch.here].
 - apply implication_intro,Branch.under,Branch.here.
Qed.
Local Lemma witness_fails {n} G (c:Carrier.carrier n) (env:nat->term n)
 (resident:derives G (Graphs.admitted c (env 2) (env 3)))
 (edge:derives G (Graphs.member (env 2) (env 3) (env 0) (env 1)))
 (sub:derives G (read c env subset_at)) : derives G falsity.
Proof.
 pose proof (all_at G c env 4 _ (env 3) sub) as at_code.
 pose proof (all_at G c _ 5 _ (env 3) at_code) as at_hull.
 change (derives G (implication (Graphs.admitted c (env 3) (env 3))
  (implication (Graphs.member (env 3) (env 3) (env 1) (env 1))
               (Graphs.member (env 3) (env 3) (env 3) (env 3))))) in at_hull.
 eapply implication_elim;[apply Graphs.no_loop|].
 eapply implication_elim;[eapply implication_elim;[exact at_hull|
  exact (Graphs.full_admitted G c _ _ resident)]|exact (Graphs.full_edge G _ _ _ _ edge)].
Qed.
Local Lemma negative_rhs {n} G (c:Carrier.carrier n) env :
 derives G (neg (read c env rhs)).
Proof.
 apply implication_intro. eapply implication_elim;[apply Branch.here|].
 apply universal_intro,universal_intro,implication_intro,implication_intro.
 eapply witness_fails.
 - apply Branch.under,Branch.here.
 - apply (proj1 (split_negative_and _ _ _ (Branch.here _ _))).
 - apply (proj2 (split_negative_and _ _ _ (Branch.here _ _))).
Qed.
Theorem line {n} G (c:Carrier.carrier n) env : derives G (read c env test).
Proof.
 apply implication_intro. eapply implication_elim.
 - eapply implication_elim;[apply Branch.here|].
   apply implication_intro,source_ex_falso. eapply implication_elim;[apply Graphs.no_loop|apply Branch.here].
 - apply implication_intro,source_ex_falso. eapply implication_elim;[apply negative_rhs|apply Branch.here].
Qed.
Theorem generalized {n} G (c:Carrier.carrier n) : derives G (sentence c Hierarchy.claim).
Proof. unfold sentence;rewrite literal;apply universal_intro,universal_intro,implication_intro,line. Qed.

Local Abbreviation fresh := (variable fzero).
Local Abbreviation previous := (variable (fsucc fzero)).
Definition stopped : formula 0 := existential (conjunction (Selector.boundary fresh)
 (existential (conjunction (Selector.level previous fresh) (sentence (Carrier.segment fresh) Hierarchy.claim)))).
Theorem finite_branch : derives [] (implication Selector.finite_branch stopped).
Proof.
 apply implication_intro.
 eapply Deduction.ex_map;[apply Branch.here|]. apply conjunction_intro;[apply Branch.here|].
 eapply Deduction.ex_map;[apply (Boundary.level_from_good _ fresh);eapply conjunction_left;apply Branch.here|].
 apply conjunction_intro;[apply Branch.here|apply generalized].
Qed.
Print Assumptions literal.
Print Assumptions generalized.
Print Assumptions finite_branch.
