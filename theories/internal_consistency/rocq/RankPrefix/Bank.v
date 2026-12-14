(** Local numerical search and division are attached to a rank interval.
    Descendants share their parent's interval. Search is also required to
    handle empty candidate classes; it promises no candidate in that case. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From ModelChoice Require Virtual Moves.
From GenRule Require Rule.
From UniformTarget Require Cut.
From ClosedCut Require Stopped.
From RankSep Require Import Rules Domain Edges Singleton.
From RankPrefix Require Division SearchBank.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation lhs x := (conjunction_left _ _ _ _ x).
Local Abbreviation rhs x := (conjunction_right _ _ _ _ x).
Definition bit_at i b:=bin Bit(V i)(V b).
Definition common i b:=
 let j:=S(Nat.max i b) in ex j(meet(bit_at j i)(bit_at j b)).
Definition cover_clause (predicate:nat->nat->form):=
 all 3(imp(meet(bit_at 3 1)(predicate 3 2))(bit_at 3 0)).
Definition palette:=[cover_clause bit_at;cover_clause common].
Definition test {n} ps (c:term n):=conjunction(ticket c)(conjunction(SearchBank.library ps c)(read window(fun _=>c)Division.laws)).
Lemma test_sub {m n} (s:Fin m->term n) ps c:fsubst s(test ps c)=test ps(tsubst s c).
Proof. unfold test;cbn [fsubst];rewrite ticket_sub,SearchBank.library_sub;f_equal;f_equal;apply natural;reflexivity. Qed.
Definition condition (ps:list form):Virtual.condition.
Proof. refine {|Virtual.test:=fun n=>@test n ps;Virtual.test_sub:=fun n m s=>@test_sub n m s ps|}.
 intros;rewrite <-(Rule.variable_formulas _ _ r _ (fun j=>@eq_refl _ (variable(r j)))),test_sub,
 (Rule.variable_terms r _ (fun _=>eq_refl));reflexivity. Defined.
Lemma standard_test {n} G ps k (cl:@derives n G(Virtual.closed Stopped.law)):derives G(test ps(numeral k)).
Proof. apply conjunction_intro;[apply Domain.standard_ticket,cl|apply conjunction_intro;[apply SearchBank.library_ground|exact(Division.standard window (fun _=>k) _ _)]]. Qed.
Local Notation "'sh' t" := (trename fsucc t) (at level 10).
Local Notation "'zv'" := (variable fzero).
Definition range {n} ps (h:term n):=existential(conjunction(test ps zv)(less_equal(sh h)zv)).
Definition name {n} ps (a h:term n):=conjunction(RankExt.Gate.name a h)(range ps h).
Lemma range_sub {n m} (f:Fin n->term m) ps h:fsubst f(range ps h)=range ps(tsubst f h).
Proof. unfold range;cbn [fsubst tsubst fin_match lift_sub];now rewrite test_sub,lift_tm. Qed.
Lemma range_ren {n m}(f:Fin n->Fin m) ps h:frename f(range ps h)=range ps(trename f h).
Proof. rewrite <-(Rule.variable_formulas _ _ f _ (fun j=>@eq_refl _ (variable(f j)))),range_sub,
 (Rule.variable_terms f _ (fun _=>eq_refl));reflexivity. Qed.
Lemma put {n} G ps (c h:term n)(bank:derives G(test ps c))(fit:derives G(less_equal h c)):derives G(range ps h).
Proof. apply(existential_intro _ _ _ c);unfold instantiate;cbn [fsubst tsubst fin_match];rewrite test_sub,instance_shift_term;apply conjunction_intro;assumption. Qed.
Lemma original {n} G ps(a h:term n)(nm:derives G(name ps a h)):derives G(Domain.name true a h).
Proof. apply conjunction_intro;[exact(lhs nm)|]. eapply existential_elim;[exact(rhs nm)|].
 rewrite <-(Rule.variable_formulas _ _ fsucc _ (fun j=>@eq_refl _ (variable(fsucc j)))),Domain.range_sub,
 (Rule.variable_terms fsucc _ (fun _=>eq_refl)).
 apply(existential_intro _ _ _ zv);unfold instantiate;cbn [fsubst tsubst fin_match];rewrite ticket_sub,instance_shift_term.
 apply conjunction_intro;[exact(lhs(lhs(here_rule _ _)))|exact(rhs(here_rule _ _))].
Qed.
Lemma inherit {n} G ps (h k:term n)(bank:derives G(range ps h))(kh:derives G(less_equal k h)):derives G(range ps k).
Proof. eapply existential_elim;[exact bank|]. rewrite range_ren.
 match goal with |-derives (?M::?J)_=>pose(v:=here_rule J M)end.
 apply(put _ ps zv _ (lhs v));eapply Cut.below_twice;[exact(Edges.good _ _ (lhs(lhs v)))|exact(rhs v)|].
 apply under;exact(Moves.proof _ _ kh _ fsucc _ (fun F H=>in_map _ _ _ H)).
Qed.
Lemma standard {n} G ps a (cl:@derives n G(Virtual.closed Stopped.law)):
 derives G(name ps(numeral a)(numeral(HierarchyTest.Readback.rank a))).
Proof. apply conjunction_intro;[apply RankExt.Gate.standard,cl|].
 eapply put;[apply standard_test,cl|apply numeral_order,Nat.le_refl]. Qed.
Lemma read_name ps {n}(e:nat->term n)i r (ne:r<>32):
 read(condition ps)e(named true i r)=name ps(e i)(e r).
Proof. unfold name,range,named,covered,bin,cap,unary;cbn [read evaluate tm];
 unfold up,set;rewrite(proj2(Nat.eqb_neq r 32)ne);reflexivity. Qed.
Print Assumptions standard.
Print Assumptions inherit.
