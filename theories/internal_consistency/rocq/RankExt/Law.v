(** Extensionality of arbitrary names on the rank restriction. Coextensionality
    supplies the common rank, so one interval pays both comparisons. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From GenRule Require Rule.
From UniformLogic Require StandardCapacity.
From RankCut Require Kernel Arithmetic Names.
From RankExt Require Import Restriction Inherit.
From RankExt Require Bank Gate Endpoint Ranks.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation lhs x := (conjunction_left _ _ _ _ x).
Local Abbreviation rhs x := (conjunction_right _ _ _ _ x).

Definition data:=Kernel.meet(Kernel.named 2 3)(Kernel.meet(Kernel.named 0 1)Ranks.same).
Lemma shared {n} G (v:nat->term n)(nm:derives G(Gate.range(v 3)))(given:derives G(Kernel.read v data)):
 derives G(equal(v 2)(v 0)).
Proof.
 eapply implication_elim;[|exact given]. eapply existential_elim;[exact nm|].
 cbn [frename];pose(u:=StandardCapacity.raised v).
 assert(re:frename fsucc(Kernel.read v data)=Kernel.read u data).
 { rewrite <-(Rule.variable_formulas _ _ fsucc (fun i=>variable(fsucc i))(fun _=>eq_refl));
   apply Kernel.natural;intro j;apply Rule.variable_terms;reflexivity. }
 rewrite re;apply implication_intro.
 match goal with |-derives (?M::?P::?J)_=>pose(A:=here_rule (P::J) M);pose(T:=under _ _ M(here_rule J P))end.
 pose(eqrank:=Endpoint.rank_agree _ u (lhs A)(lhs(rhs A))(rhs(rhs A))).
 exact(Bank.at_interval _ u (variable fzero)(lhs T)(lhs A)(lhs(rhs A))(rhs T)
   (StandardCapacity.move_bound _ _ _ _ eqrank(rhs T))(rhs(rhs A))).
Qed.

Lemma restrict_obs :seq [observation false](observation true).
Proof. gen;gen;assume;apply(applyA _ (named false 4 5));[apply(use_at _ 5),(use_at _ 4);hyp|apply widen;hyp]. Qed.
Definition ext:=iffH(old Ranks.identity)(observation true).
Theorem extensional :seq [] (quantified ext).
Proof. gen;gen;assume;gen;gen;assume;apply hpair;assume.
 - apply(have _ (observation false));[|from_list restrict_obs].
   apply(applyA _ (old Ranks.identity));[|hyp].
   from_list (Endpoint.ident_rows :seq [] (arrow(old Ranks.identity)(observation false))).
 - apply(have _ (observation false));[from_list all_rows|].
   intros n v.
   match goal with |-derives ?J _=>pose(D:=J)end.
   assert(rows:derives D(Kernel.read v Ranks.same))by apply here_rule.
   assert(A:derives D(Gate.name(v 2)(v 3)))by(apply under,under,here_rule).
   assert(B:derives D(Gate.name(v 0)(v 1)))by(apply under,under,under,here_rule).
   pose(input:=conjunction_intro _ _ _ _ (lhs A)(conjunction_intro _ _ _ _ (lhs B)rows)).
   pose(code:=shared D v(rhs A)input).
   pose(rank:=Endpoint.rank_agree D v(lhs A)(lhs B)rows).
   apply implication_intro;match goal with |-derives (?M::?J)_=>pose(against:=here_rule J M)end.
   exact(implication_elim _ _ _ _ (implication_elim _ _ _ _ against(under _ _ _ code))(under _ _ _ rank)).
Qed.
Theorem full {n} G (a h:term n)(nm:derives G(Gate.name a h)):derives G(Gate.name h h).
Proof. apply conjunction_intro;[exact(Names.full _ a h(lhs nm))|exact(rhs nm)]. Qed.
Theorem unique {n} G (a h k:term n)(one:derives G(Gate.name a h))(two:derives G(Gate.name a k)):derives G(equal h k).
Proof. exact(Names.unique _ a h k(lhs one)(lhs two)). Qed.
Print Assumptions extensional.
Print Assumptions full.
Print Assumptions unique.
