(** Forget the auxiliary rank when comparing objects. Membership is a
    predicate on the two set codes, independent of how their ranks are read. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Language.
From HierarchyTest Require Graphs Language Standard.
From RankCut Require Import Arithmetic Names Kernel Geometry.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation v0 := (variable fzero).
Local Abbreviation lift := (trename fsucc).
Definition domain {n}(a:term n):=existential(name(lift a)v0).
Definition has {n}(a b:term n):=existential(existential
 (conjunction(name(lift(lift a))(lift v0))(conjunction(name(lift(lift b))v0)
 (Graphs.member(lift(lift a))(lift v0)(lift(lift b))v0)))).
Lemma named_domain {n} G (a h:term n)(nm:derives G(name a h)):derives G(domain a).
Proof. apply(existential_intro _ _ _ h);unfold instantiate;rewrite name_sub,instance_shift_term;exact nm. Qed.
Lemma graph_total {n} G (a:term n)(d:derives G(domain a)):
 derives G(existential(conjunction(name(lift a)v0)(domain v0))).
Proof. eapply existential_elim;[exact d|].
 pose(F:=fun n (x:term n)=>existential(conjunction(name(lift x)v0)(domain v0))).
 assert(re:forall n (t:term n),frename fsucc(F n t)=F (S n)(lift t)).
 { intros;rewrite <-(GenRule.Rule.variable_formulas _ _ fsucc (fun i=>variable(fsucc i)) (fun _=>eq_refl));
 unfold F,domain;cbn [fsubst tsubst fin_match lift_sub];rewrite !name_sub,!Language.L.lift_tm;
 rewrite (GenRule.Rule.variable_terms fsucc _ (fun _=>eq_refl));reflexivity. }
 match goal with |-derives ?J _=>change(derives J(frename fsucc(F n a)))end;rewrite re.
 apply(existential_intro _ _ _ v0);unfold instantiate,domain;cbn [fsubst];
 rewrite !name_sub,Language.L.lift_tm,instance_shift_term.
 apply conjunction_intro;[apply here_rule|apply(existential_intro _ _ _ v0);unfold instantiate;rewrite name_sub,instance_shift_term;
 eapply Names.full;apply here_rule]. Qed.
Lemma same_rank {n} G(a b h k:term n)(old:derives G(name a h))(other:derives G(name b k))(id:derives G(equal a b)):
 derives G(equal h k).
Proof. apply(Names.unique _ b h k);[|exact other].
 pose(F:=name (@variable (S n) fzero)(lift h)).
 assert(inst:forall t,instantiate F t=name t h)by(intro;unfold instantiate,F;rewrite name_sub,instance_shift_term;reflexivity).
 rewrite <-(inst b);eapply equality_replace;[exact id|rewrite inst;exact old]. Qed.
Lemma source_identity {n} G(a b h k:term n)(old:derives G(name a h))(other:derives G(name b k)):
 derives G(iff(equal a b)(neg(implication(equal a b)(neg(equal h k))))).
Proof. apply conjunction_intro;apply implication_intro.
 - apply implication_intro;eapply implication_elim;[eapply implication_elim;[apply here_rule|apply under,here_rule]|].
   apply(same_rank _ a b);[apply under,under;exact old|apply under,under;exact other|apply under,here_rule].
 - apply classical,implication_intro;eapply implication_elim;[apply under,here_rule|].
   apply implication_intro,implication_intro;eapply implication_elim;[apply under,under,here_rule|apply under,here_rule]. Qed.
Lemma align {n} G(a b h k i j:term n)(old:derives G(name a h))(other:derives G(name b k))
 (one:derives G(name a i))(two:derives G(name b j))(e:derives G(Graphs.member a i b j)):
 derives G(Graphs.member a h b k).
Proof. pose(F:=Graphs.member(lift a)v0(lift b)(lift j)).
 assert(fi:forall t,instantiate F t=Graphs.member a t b j)by(intro;unfold instantiate,F;rewrite Language.edge_sub,!instance_shift_term;reflexivity).
 pose(U:=Graphs.member(lift a)(lift h)(lift b)v0).
 assert(ui:forall t,instantiate U t=Graphs.member a h b t)by(intro;unfold instantiate,U;rewrite Language.edge_sub,!instance_shift_term;reflexivity).
 rewrite <-(ui k);apply(equality_replace _ _ U j k);[exact(Names.unique _ b j k two other)|rewrite ui].
 rewrite <-(fi h);apply(equality_replace _ _ F i h);[exact(Names.unique _ a i h one old)|rewrite fi;exact e]. Qed.
Definition raw := ex 8(ex 9(meet(named 0 8)(meet(named 2 9)(edge 0 8 2 9)))).
Lemma raw_read :seq [named 0 1;named 2 3] (arr raw(edge 0 1 2 3)).
Proof. assume;fresh_ex 8 10 (ex 9(meet(named 0 8)(meet(named 2 9)(edge 0 8 2 9))));
 [hyp|]. fresh_ex 9 11 (meet(named 0 10)(meet(named 2 9)(edge 0 10 2 9)));[apply mem;left;reflexivity|].
 intros n v;cbn [map];eapply align;
 [apply under,under,under,here_rule|apply under,under,under,under,here_rule|eapply conjunction_left;apply here_rule|
 eapply conjunction_left,conjunction_right;apply here_rule|eapply conjunction_right,conjunction_right;apply here_rule]. Qed.
Lemma raw_write :seq [named 0 1;named 2 3] (arr(edge 0 1 2 3)raw).
Proof. assume;apply(giveEx _ 8 1);[reflexivity|];apply(giveEx _ 9 3);[reflexivity|];apply pair;[hyp|apply pair;hyp]. Qed.
Theorem edge_agreement {n} G(a h b k:term n)(one:derives G(name a h))(two:derives G(name b k)):
 derives G(iff(has a b)(Graphs.member a h b k)).
Proof. pose(v:=fun i=>match i with 0=>a|1=>h|2=>b|_=>k end).
 assert(put:forall x y,seq [named 0 1;named 2 3](arr x y)->derives G(implication(read v x)(read v y))).
 { intros x y p. pose proof (introA [] _ _ (introA _ _ _ p) n v)as rule.
   eapply implication_elim;[eapply implication_elim;[apply weakening with(Γ:=[]);[exact rule|intros z zz;inversion zz]|exact two]|exact one]. }
 apply conjunction_intro;[exact(put _ _ raw_read)|exact(put _ _ raw_write)]. Qed.
Theorem standard_edge {n} e (a h b k:term n)(one:Standard.sat e(name a h))(two:Standard.sat e(name b k)):
 Standard.sat e(Graphs.member a h b k) <-> AppendixA.FiniteCodes.member (Standard.number e a)(Standard.number e b).
Proof. apply Standard.edge_value;apply (proj1(Standard.band_value _ _ _));[exact(proj1(proj1(proj1 one)))|exact(proj1(proj1(proj1 two)))]. Qed.
Print Assumptions graph_total.
Print Assumptions source_identity.
Print Assumptions edge_agreement.
Print Assumptions standard_edge.
