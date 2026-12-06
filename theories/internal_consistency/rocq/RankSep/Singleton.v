(** The observer and both parameters vary in R. The only witnesses in the
    positive case are a numerical power and its coordinate below the base. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformTarget Require Cut.
From RankWitness Require StandardMember.
From HierarchyTest Require Graphs Language.
From RankCut Require Arithmetic Objects.
From RankExt Require Endpoint.
From RankSep Require Import Rules Mask Edges Dyadic Domain.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation lhs x:=(conjunction_left _ _ _ _ x).
Local Abbreviation rhs x:=(conjunction_right _ _ _ _ x).
Definition identity:=andH(bin Id(V 6)(V 0))(bin Id(V 7)(V 1)).
Definition match_row:=andH(member 6 7 2 3)identity.
Definition rows s:=forall_name s 6 7(iffH(member 6 7 4 5)match_row).
Definition actual s:=ex 4(ex 5(meet(named s 4 5)(rows s))).
Definition goal s:=no(forall_name s 4 5(no(rows s))).
Definition present:=member 0 1 2 3.
Definition has_power:=bin Power(V 0)(V 4).
Definition context s:=[paid;fits 0;fits 4;fits 5;has_power;named s 4 5;named s 0 1;present].
Lemma move {n} G (i r b j a h:term n)(eq:derives G(equal i b))(rank:derives G(equal r j))
 (edge:derives G(Graphs.member i r a h)):derives G(Graphs.member b j a h).
Proof. pose(F:=fun x y:term (S n)=>Graphs.member x y(trename fsucc a)(trename fsucc h)).
 assert(one:forall t,instantiate(F(variable fzero)(trename fsucc r))t=Graphs.member t r a h)
 by(intro;unfold instantiate,F;rewrite Language.edge_sub,!instance_shift_term;reflexivity).
 assert(two:forall t,instantiate(F(trename fsucc b)(variable fzero))t=Graphs.member b t a h)
 by(intro;unfold instantiate,F;rewrite Language.edge_sub,!instance_shift_term;reflexivity).
 rewrite <-(two j);eapply equality_replace;[exact rank|rewrite two, <-(one b);eapply equality_replace;[exact eq|rewrite one;exact edge]]. Qed.
Lemma read_name {n} s(e:nat->term n)i r (ne:r<>32):read window e(named s i r)=name s(e i)(e r).
Proof. destruct s;[|reflexivity]. unfold named,covered,name,range;cbn [read tm evaluate bin unary cap];f_equal;f_equal;f_equal.
 unfold up,set;destruct(PeanoNat.Nat.eqb_spec r 32);subst;try contradiction;reflexivity. Qed.
Local Ltac fetch e H P:=constr:(mem window H P ltac:(cbn;tauto) _ e).
Lemma equivalence s:seq window(context s)(rows s).
Proof.
 unfold rows,forall_name;do 2 (apply gen;[destruct s;reflexivity|]);assume;apply hpair;assume.
 - apply(have window _ identity).
   { match goal with |-seq _ ?H _=>intros n e;
     let value:=fetch e H paid in pose(t:=value);let value:=fetch e H (fits 0) in pose(bf:=value);let value:=fetch e H (fits 4) in pose(pf:=value);
     let value:=fetch e H (fits 5) in pose(kf:=value);let value:=fetch e H has_power in pose(P:=value);
     let value:=fetch e H (named s 6 7) in pose(x:=value);let value:=fetch e H (named s 4 5) in pose(z:=value);let value:=fetch e H (named s 0 1) in pose(b:=value);
     let value:=fetch e H (member 6 7 4 5) in pose(row:=value) end.
     rewrite read_name in x,z,b by discriminate.
     pose(v:=observe _ (e 32)(e 6)(e 7)(e 4)(e 5)(lhs t)kf(original _ _ _ _ x)(original _ _ _ _ z)row).
     pose(eq:=only _ (e 32)(e 0)(e 4)(e 6)t bf pf(lhs v)P(rhs v)).
     pose(er:=Objects.same_rank _ _ _ _ _ (original _ _ _ _ x)(original _ _ _ _ b)eq).
     apply implication_intro;eapply implication_elim;[eapply implication_elim;[apply here_rule|apply under;exact eq]|apply under;exact er]. }
   apply hpair;[|hyp].
   match goal with |-seq _ ?H _=>pose(E:=hleft window H _ _ (mem window H identity ltac:(cbn;tauto)));
    pose(R:=hright window H _ _ (mem window H identity ltac:(cbn;tauto)));intros n e;let value:=fetch e H present in pose(pr:=value) end.
   exact(move _ _ _ _ _ _ _ (eq_sym_rule _ _ _ (E n e))(eq_sym_rule _ _ _ (R n e))pr).
 - apply(have window _ identity);[apply(hright _ _(member 6 7 2 3));hyp|].
   match goal with |-seq _ ?H _=>pose(E:=hleft window H _ _ (mem window H identity ltac:(cbn;tauto)));
    pose(R:=hright window H _ _ (mem window H identity ltac:(cbn;tauto)));intros n e;
    let value:=fetch e H paid in pose(t:=value);let value:=fetch e H (fits 0) in pose(bf:=value);let value:=fetch e H (fits 4) in pose(pf:=value);let value:=fetch e H (fits 5) in pose(kf:=value);
    let value:=fetch e H has_power in pose(P:=value);let value:=fetch e H (named s 0 1) in pose(b:=value);let value:=fetch e H (named s 4 5) in pose(z:=value)end.
   rewrite read_name in b,z by discriminate.
   pose(yes:=onset _ (e 32)(e 0)(e 4)(rhs t)pf(Cut.reflexive _ _ (Cut.down _ _ _ (good _ _ t)pf))P).
   pose(edge:=publish _ (e 32)(e 0)(e 1)(e 4)(e 5)(lhs t)kf bf(original _ _ _ _ b)(original _ _ _ _ z)yes).
   exact(move _ _ _ _ _ _ _ (eq_sym_rule _ _ _ (E n e))(eq_sym_rule _ _ _ (R n e))edge).
Qed.
Definition empty_at:=andH(bin Id(V 4)(N 0))(bin Id(V 5)(N 0)).
Lemma empty_rows s:seq window[empty_at;no present](rows s).
Proof. unfold rows,forall_name;do 2 (apply gen;[reflexivity|]);assume;apply hpair;assume;apply falseE.
 - match goal with |-seq _ ?H _=>pose(E:=hright window H _ _ (mem window H empty_at ltac:(cbn;tauto)));
   intros n e;let value:=fetch e H (member 6 7 4 5) in pose(row:=value)end.
   pose(F:=UniformTest.Order.member(trename fsucc(e 7))(@variable (S n) fzero)).
   assert(I:forall t,instantiate F t=UniformTest.Order.member(e 7)t)by(intro;unfold F,instantiate;rewrite Arithmetic.lt_sub,instance_shift_term;reflexivity).
   eapply(StandardMember.predecessors _ (e 7)0);[match goal with |-derives ?J _=>change(derives J(UniformTest.Order.member(e 7)zero))end;rewrite <-(I zero);eapply equality_replace;[exact(E n e)|rewrite I;exact(lhs row)]|intros;lia].
 - apply(useA _ _ present);[hyp|].
   match goal with |-seq _ ?H _=>pose(C:=mem window H match_row ltac:(cbn;tauto));pose(id:=hright window H _ _ C);
   intros n e;exact(move _ _ _ _ _ _ _ (hleft _ _ _ _ id n e)(hright _ _ _ _ id n e)(hleft _ _ _ _ C n e))end.
Qed.
Lemma absent s:seq window[no present;named s 2 3](actual s).
Proof. intros n e. apply(ex_at window _ e 4 _ zero),(ex_at window _ _ 5 _ zero),conjunction_intro.
 - rewrite read_name by discriminate. apply(empty_name _ s(e 2)(e 3)).
   rewrite <- (read_name s e 2 3 ltac:(discriminate));apply under,here_rule.
 - eapply(supply _ _ _ _ _ (empty_rows s));constructor;[|constructor;[apply here_rule|constructor]].
   apply implication_intro;eapply implication_elim;[eapply implication_elim;[apply here_rule|apply equality_refl]|apply equality_refl].
Qed.
Lemma literal s:seq window[actual s](goal s).
Proof. assume;unfold actual. openw 4 (ex 5(meet(named s 4 5)(rows s)));[hyp|].
 openw 5 (meet(named s 4 5)(rows s));[hyp|].
 apply(useA _ _(rows s));[apply(useA _ _(named s 4 5));[apply(take _ _ 5),(take _ _ 4);hyp|apply(left _ _ _(rows s));hyp]|
 apply(right _ _(named s 4 5));hyp]. Qed.
Print Assumptions equivalence.
Print Assumptions absent.
