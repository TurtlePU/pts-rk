(** The interval refinement lives on ranks. A name shares its arithmetic
    certificate with every smaller admitted coordinate. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformTarget Require Cut.
From GenRule Require Rule.
From UniformLogic Require StandardCapacity.
From ClosedCut Require Stopped Carrier.
From ModelChoice Require Virtual Choice Moves.
From Algebraic Require Selection.
From RankCut Require Arithmetic Standard Names.
From RankExt Require Gate Inherit Endpoint.
From RankSep Require Import Rules Interval Dyadic Edges.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation lhs x:=(conjunction_left _ _ _ _ x).
Local Abbreviation rhs x:=(conjunction_right _ _ _ _ x).
Definition range {n}(h:term n):=existential(conjunction(ticket(variable fzero))(less_equal(trename fsucc h)(variable fzero))).
Definition name {n}(s:bool)(x h:term n):=if s then conjunction(Gate.name x h)(range h) else Gate.name x h.
Definition covered r:=ex 32(meet(unary Extra cap)(bin Le(V r)cap)).
Definition named s i r:=if s:bool then meet(bin Name(V i)(V r))(covered r) else bin Name(V i)(V r).
Definition member i r a h:=atom Edge(V i)(V r)(V a)(V h).
Definition forall_name s i r p:=all i(all r(imp(named s i r)p)).
Lemma range_sub {n m}(f:Fin n->term m)h:fsubst f(range h)=range(tsubst f h).
Proof. unfold range;cbn [fsubst tsubst fin_match lift_sub];now rewrite ticket_sub,Uniform.Language.lift_tm. Qed.
Lemma down {n} G (r h:term n)(bank:derives G(range h))(le:derives G(less_equal r h)):derives G(range r).
Proof. eapply existential_elim;[exact bank|].
 rewrite <-(Rule.variable_formulas _ _ fsucc _ (fun j=>@eq_refl _ (variable(fsucc j)))),range_sub,(Rule.variable_terms fsucc _ (fun _=>eq_refl)).
 match goal with |-derives (?M::?J)_=>pose(P:=here_rule J M)end.
 apply(existential_intro _ _ _ (variable fzero));unfold instantiate;cbn [fsubst tsubst fin_match];
 rewrite ticket_sub,instance_shift_term;apply conjunction_intro;[exact(lhs P)|].
 eapply Cut.below_twice;[exact(good _ _(lhs P))|exact(rhs P)|].
 apply under;exact(Moves.proof _ _ le _ fsucc _ (fun F f=>in_map _ _ _ f)). Qed.
Lemma old {n} G s(x h:term n):derives G(name s x h)->derives G(Gate.name x h).
Proof. destruct s;intros d;[exact(lhs d)|exact d]. Qed.
Lemma original {n} G s(x h:term n)(nm:derives G(name s x h)):derives G(Arithmetic.name x h).
Proof. exact(lhs(old G s x h nm)). Qed.
Lemma transfer {n} G s(a h p k:term n)(src:derives G(name s a h))
 (coord:derives G(Arithmetic.coordinate p k))(ph:derives G(less_equal p h))(kh:derives G(less_equal k h)):
 derives G(name s p k).
Proof. pose(o:=old G s a h src).
 pose(v:=conjunction_intro _ _ _ _ (inherit_name G a h p k(lhs o)coord ph kh)(Inherit.down G k h(rhs o)kh)).
 destruct s;[exact(conjunction_intro _ _ _ _ v(down G k h(rhs src)kh))|exact v]. Qed.
Lemma standard_ticket {n} G c (cl:@derives n G(Virtual.closed Stopped.law)):derives G(ticket(numeral c)).
Proof. apply conjunction_intro;[|exact(Interval.standard Stopped.law (fun _=>c) n G)].
 apply conjunction_intro;[apply ClosedCut.Carrier.numeral_member;[apply Choice.standard|exact cl]|].
 exact(conjunction_intro _ _ _ _ (numeral_order G 0 c ltac:(lia))
 (conjunction_intro _ _ _ _ (Gate.finite_digits G c cl)(Gate.finite_arithmetic G c))). Qed.
Lemma standard_range {n} G c (cl:@derives n G(Virtual.closed Stopped.law)):derives G(range(numeral c)).
Proof. apply(existential_intro _ _ _ (numeral c));unfold instantiate;cbn [fsubst tsubst fin_match];
 rewrite ticket_sub,instance_shift_term;apply conjunction_intro;[apply standard_ticket,cl|apply numeral_order;lia]. Qed.
Lemma standard {n} G s a (cl:@derives n G(Virtual.closed Stopped.law)):
 derives G(name s(numeral a)(numeral(HierarchyTest.Readback.rank a))).
Proof. destruct s;[apply conjunction_intro;[apply Gate.standard|apply standard_range]|apply Gate.standard];exact cl. Qed.
Lemma empty_name {n} G s(a h:term n)(src:derives G(name s a h)):derives G(name s zero zero).
Proof. assert(z:derives G(less_equal zero h)).
 { eapply disjunction_elim;[exact(Uniform.Standard.compare_at _ h 0)| |apply here_rule].
   apply(bound_cases _ 0 h);[apply here_rule|intros i fit;assert(i=0)by lia;subst].
   apply(Uniform.GroundLogic.replace_name _ empty 0 (Uniform.Language.Le(N 0)(V 0)) zero h);
   [apply eq_sym_rule,here_rule|apply(numeral_order _ 0 0);lia]. }
 exact(transfer G s a h zero zero src(RankCut.Standard.coord _ 0)z z). Qed.
Print Assumptions standard.
Print Assumptions transfer.
