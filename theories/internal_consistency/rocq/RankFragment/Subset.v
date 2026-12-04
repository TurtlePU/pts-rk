(** Open both witnesses from the finite arithmetic family and read their
    exact bit equation in every extension of the object proof context. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From ModelChoice Require Moves.
From GenRule Require Rule.
From HierarchyTest Require Graphs.
From RankSep Require Import Rules Domain.
From RankMeet Require Rows.
From RankPrefix Require Bank Policy Family.
From RankFragment Require Import Reading.
From RankFragment Require Ranked.
Import FirstOrder FunctionalSyntax ListNotations.
Local Notation "'sh' x":=(trename fsucc x)(at level 10).
Local Notation "'zv'":=(variable fzero).
Local Abbreviation lhs u := (conjunction_left _ _ _ _ u).
Local Abbreviation rhs u := (conjunction_right _ _ _ _ u).
Definition exact {n} p(a w y:term n):=universal(iff (Graphs.bit zv(sh y))
 (conjunction(Graphs.bit zv(sh a))(Policy.meaning p zv(sh w)))).
Lemma means_sub p {n m}(f:Fin n->term m)x w:
 fsubst f(Policy.meaning p x w)=Policy.meaning p(tsubst f x)(tsubst f w).
Proof. pose(e:=fun j=>if PeanoNat.Nat.eqb j 0 then x else w).
 change x with (e 0) at 1;change w with (e 1) at 1;rewrite <-(Policy.expansion p Edges.window n e 0 1).
 rewrite (Logic.natural _ f _ e (fun i=>tsubst f(e i)) (fun _=>eq_refl)),Policy.expansion;reflexivity. Qed.
Lemma exact_sub p {n m}(f:Fin n->term m)a w y:
 fsubst f(exact p a w y)=exact p(tsubst f a)(tsubst f w)(tsubst f y).
Proof. unfold exact,iff;cbn [fsubst];now rewrite !HierarchyTest.Language.bit_sub,means_sub,!lift_tm. Qed.
Lemma exact_ren p {n m}(f:Fin n->Fin m)a w y:
 frename f(exact p a w y)=exact p(trename f a)(trename f w)(trename f y).
Proof. rewrite <-(Rule.variable_formulas _ _ f _ (fun j=>@eq_refl _ (variable(f j)))),exact_sub;
 now rewrite !(Rule.variable_terms f _ (fun j=>eq_refl)). Qed.
Lemma at_bit p {n} G (a w y x:term n)(eq:derives G(exact p a w y)):
 derives G(iff(Graphs.bit x y)(conjunction(Graphs.bit x a)(Policy.meaning p x w))).
Proof. pose(v:=universal_elim _ _ _ x eq);unfold exact,instantiate,iff in v;cbn [fsubst]in v;
 rewrite !HierarchyTest.Language.bit_sub,means_sub,!instance_shift_term in v;exact v. Qed.
Definition bounded_use {n} G menu p(a h w:term n)(Z:formula n):=
 forall m J (f:Fin n->Fin m),Moves.include G J f->forall y r:term m,
 derives J(Bank.name menu y r)->derives J(less_equal r(trename f h))->derives J(exact p(trename f a)(trename f w)y)->derives J(frename f Z).
Theorem bounded_choice {n} G ps p(a h w:term n) Z (listed:In p ps)(base:derives G(Bank.name(Family.menu ps)a h))
 (go:bounded_use G (Family.menu ps)p a h w Z):derives G Z.
Proof.
 set(menu:=Family.menu ps);set(C:=Bank.condition menu).
 set(e:=fun j=>match j with 0=>w|2=>a|_=>h end).
 assert(v:derives G(read C e(Ranked.realized p))).
 { apply(supply C _ e _ _ (Ranked.install ps p listed));constructor;[unfold C;rewrite Bank.read_name by discriminate;exact base|constructor]. }
 eapply existential_elim;[exact v|].
 match goal with |-derives (?M::?J)_=>pose(r:=rhs(here_rule J M))end.
 eapply existential_elim;[exact r|].
 match goal with |-derives (?M::?J)_=>pose(data:=here_rule J M)end.
 match type of data with derives ?J _=>assert(nm:derives J (Bank.name menu(variable(fsucc fzero))zv))end.
 { pose(nm:=lhs(lhs data));clearbody nm;match type of data with derives ?J _=>change(derives J (read C(up(up e 4)5)(Domain.named true 4 5)))in nm end;
   unfold C in nm;rewrite Bank.read_name in nm by discriminate;exact nm. }
 match type of data with derives ?J _=>assert(bits:derives J (exact p(Tuple.twice a)(Tuple.twice w)(sh zv)))end.
 { replace (exact p(Tuple.twice a)(Tuple.twice w)(sh zv)) with (read C(up(up e 4)5)(Policy.exact_bits p)).
   - exact(rhs data).
   - unfold Policy.exact_bits,Policy.required,Rows.digit,bin;cbn [read evaluate tm];rewrite !Policy.expansion;reflexivity. }
 match goal with |-derives ?J _=>assert(inc:Moves.include G J(fun j=>fsucc(fsucc j))) end.
 { intros F H;right;apply in_map_iff;exists(frename fsucc F);split;[apply Moves.form_comp;reflexivity|right;now apply in_map]. }
 rewrite (Moves.form_comp Z _ _ fsucc fsucc (fun j=>fsucc(fsucc j)) (fun _=>eq_refl)).
 apply(go _ _ _ inc (sh zv)zv nm).
 - rewrite <-(Moves.term_comp h fsucc fsucc _ (fun _=>eq_refl));exact(rhs(lhs data)).
 -
 rewrite <-(Moves.term_comp a fsucc fsucc _ (fun _=>eq_refl)),<-(Moves.term_comp w fsucc fsucc _ (fun _=>eq_refl)).
 exact bits.
Qed.
Definition use {n} G menu p(a w:term n)(Z:formula n):=
 forall m J (f:Fin n->Fin m),Moves.include G J f->forall y r:term m,
 derives J(Bank.name menu y r)->derives J(exact p(trename f a)(trename f w)y)->derives J(frename f Z).
Theorem choose {n} G ps p(a h w:term n) Z (listed:In p ps)(base:derives G(Bank.name(Family.menu ps)a h))
 (go:use G (Family.menu ps)p a w Z):derives G Z.
Proof. apply(bounded_choice G ps p a h w Z listed base);intros m J f inc y r nm _ eq;exact(go _ _ _ inc y r nm eq). Qed.
Print Assumptions bounded_choice.
Print Assumptions choose.
