(** Pure scalar tests on an interval. Spacing of powers compares two
    power-table rows. Disjointness of division blocks contains no powers.
    Rank coverage applies to every number below a complete level. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language GroundLogic.
From HierarchyTest Require Readback Numerals.
From RankWitness Require StandardMember.
From RankExt Require Powers.
From RankCut Require Arithmetic Standard.
From RankSep Require Import Logic.
Import FirstOrder FunctionalSyntax ListNotations.
Definition bind slots p:=fold_right(fun i body=>bounded i cap body)p slots.
Definition twice x:=Plus x x.
Definition oddpart q v t:=Plus(Times(Next(twice q))v)t.
Definition evenpart d v:=Times(twice d)v.
Definition normal_row:=(meet(bin Le(N 0)(V 0))(bin Id(oddpart(N 0)(V 0)(N 0))(V 0))).
Definition normal:=bind [0] normal_row.
Definition blocks_row:=(imp(bin Le(Next(V 2))(V 1))
 (meet(bin Le(V 1)(oddpart(V 0)(V 1)(V 2)))
 (no(bin Id(oddpart(V 0)(V 1)(V 2))(evenpart(V 3)(V 1)))))).
Definition blocks:=bind [0;1;2;3] blocks_row.
Definition gap:=union(bin Id(V 0)(V 2))(union(no(bin Le(V 3)(V 1)))
 (witness 4 cap(bin Id(V 1)(evenpart(V 4)(V 3))))).
Definition spacing_row:=(imp(bin Power(V 0)(V 1))(imp(bin Power(V 2)(V 3))gap)).
Definition spacing:=bind [0;1;2;3] spacing_row.
Definition fibers_row:=(imp(bin Band(V 1)(V 1))(imp(bin Le(V 0)(V 1))
 (witness 2 (V 1)(bin Coordinate(V 0)(V 2))))).
Definition fibers:=bind [0;1] fibers_row.
Definition laws:=meet normal(meet blocks(meet spacing fibers)).
Definition proves C v P:=forall n G,@derives n G(read C(names v)P).
Lemma bounded_ground C v i P (ne:i<>32)(all:forall j,j<=v 32->proves C(set v i j)P):
 proves C v(bounded i cap P).
Proof. intros n G;apply universal_intro,implication_intro.
 pose(e:=@names (S n) v). pose(x:=@variable (S n) fzero).
 assert(ch:read C(up(@names n v)i)P=read C(set e i x)P).
 { apply agree;intros j _;unfold up,set,e,names,x;destruct(j=?i);auto using rename_numeral. }
 match goal with |-derives ?J _=>change(derives J(read C(up(@names n v)i)P))end. rewrite ch,<-instance.
 apply(bound_instance _ (v 32));[|intros j fit;rewrite instance].
 - match goal with |-derives (?M::?J)_=>pose proof(here_rule J M)as bound end.
   match goal with |-derives ?J _=>change (derives J (less_equal ((up(@names n v)i)i) (tm(up(@names n v)i)cap))) in bound end.
   unfold cap,up,set in bound;cbn [tm] in bound;unfold names in bound;rewrite Nat.eqb_refl,(proj2(Nat.eqb_neq 32 i)ltac:(lia)),rename_numeral in bound;exact bound.
 - assert(eq:read C(set e i(numeral j))P=read C(names(set v i j))P).
   { apply agree;intros k _;unfold e,names,set;destruct(k=?i);reflexivity. }
   rewrite eq;apply all,fit.
Qed.
Lemma ground_slots C slots P : forall v,
 (~In 32 slots) ->
 (forall w,(forall i, In i slots -> w i<=w 32) ->
    (forall i,~In i slots -> w i=v i) -> proves C w P) ->
 proves C v(bind slots P).
Proof. induction slots as [|i l ih];intros v no go.
 - apply go;[intros j []|reflexivity].
 - apply bounded_ground;[intro E;apply no;now left|intros j fit].
   apply ih;[intro inside;apply no;now right|].
   intros w ok same;apply go.
   + intros k [<-|h];[|apply ok,h]. destruct(in_dec Nat.eq_dec i l)as[H|H];[apply ok,H|].
     rewrite(same i H),(same 32 ltac:(intro H';apply no;now right));unfold set;
     rewrite Nat.eqb_refl,(proj2(Nat.eqb_neq 32 i)ltac:(intro E;apply no;left;lia));exact fit.
   + intros k outside;rewrite same by(intro H;apply outside;now right);unfold set;
     rewrite(proj2(Nat.eqb_neq k i)ltac:(intro E;apply outside;now left));reflexivity.
Qed.
Local Ltac start:=apply ground_slots;[simpl;intuition congruence|intros w fit _ n G].

Lemma division_gap q v t d (sm:S t<=v): (S(q+q))*v+t<>(d+d)*v.
Proof. destruct(Nat.le_gt_cases d q);nia. Qed.
Lemma power_bad {n} G i p (ne:p<>2^i):@derives n G(neg(Arithmetic.power(numeral i)(numeral p))).
Proof.
 pose(v:=set(fun _=>i)1 p);pose proof(Powers.reject_table v ne n G)as bad.
 unfold Arithmetic.power;erewrite fm_ext;[exact bad|intros j;unfold v,names,set;destruct(j=?1);reflexivity].
Qed.
Theorem standard C v:proves C v laws.
Proof. intros dim ctx;apply conjunction_intro.
 - unfold normal. start. apply conjunction_intro;[apply numeral_order;lia|].
   exact(eq_yes w (oddpart(N 0)(V 0)(N 0))(V 0) ltac:(cbn;lia) n G).
 - apply conjunction_intro.
   + unfold blocks. start. destruct(Nat.le_gt_cases(S(w 2))(w 1))as[sm|bad].
     * apply implication_intro,conjunction_intro.
       -- apply (le_yes w(V 1)(oddpart(V 0)(V 1)(V 2)));cbn;nia.
       -- apply (eq_no w (oddpart(V 0)(V 1)(V 2))(evenpart(V 3)(V 1)));cbn [value];apply division_gap,sm.
     * apply implication_intro,source_ex_falso;eapply implication_elim;[apply (above_bound _ (S(w 2))(w 1));lia|apply here_rule].
   + apply conjunction_intro.
     * unfold spacing. start. apply implication_intro,implication_intro.
       destruct(Nat.eq_dec (w 1)(2^(w 0)))as[A|A];[|apply source_ex_falso;eapply implication_elim;[apply power_bad,A|apply under,here_rule]].
       destruct(Nat.eq_dec (w 3)(2^(w 2)))as[B|B];[|apply source_ex_falso;eapply implication_elim;[apply power_bad,B|apply here_rule]].
       destruct(Nat.compare_spec(w 0)(w 2))as[same|less|more].
       -- exact(disjunction_left _ _ _ _ (eq_yes w(V 0)(V 2)same _ _)).
       -- apply disjunction_right,disjunction_left,(above_bound _ (w 3)(w 1));rewrite A,B;apply Nat.pow_lt_mono_r;lia.
       -- set(d:=2^(w 0-S(w 2))). assert(prod:w 1=(d+d)*w 3).
          { rewrite A,B;replace(w 0)with(S(w 0-S(w 2))+w 2)at 1 by lia;rewrite Nat.pow_add_r;unfold d;cbn;lia. }
          assert(small:d<=w 32)by(pose proof(fit 1 ltac:(simpl;auto));assert(0<w 3)by(rewrite B;pose proof(Nat.pow_nonzero 2 (w 2) ltac:(lia));lia);nia).
          apply disjunction_right,disjunction_right,(ex_at C _ _ 4 _ (numeral d)),conjunction_intro;[apply numeral_order,small|].
          exact(eq_yes (set w 4 d)(V 1)(evenpart(V 4)(V 3)) prod _ _).
     * unfold fibers. start. apply implication_intro,implication_intro.
       destruct(Nat.le_gt_cases(w 0)(w 1))as[le|bad];[|apply source_ex_falso;eapply implication_elim;[exact(above_bound _ _ _ bad)|apply here_rule]].
       set(r:=Readback.rank(w 0)).
       pose proof(StandardMember.rank_monotone _ _ le)as mono;fold r in mono.
       match goal with |-derives (?M::?B::?J)_=>pose proof(Numerals.decode _ (w 1)(numeral(w 1))(under _ _ M (here_rule J B)))as fixed end.
       destruct(Nat.eq_dec(w 1)(Readback.rank(w 1)))as[E|E];[|apply source_ex_falso;eapply implication_elim;[exact(theory _ _ _ (ax_neq _ _ E))|exact fixed]].
       apply(ex_at C _ _ 2 _ (numeral r)),conjunction_intro;[apply numeral_order;lia|apply Standard.coord].
Qed.
Print Assumptions standard.
