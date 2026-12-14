(** Projection and realization of the actual finite-capacity certificate in
    the arithmetic structure with one split fibre. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From AppendixA Require FiniteCodes.
From Uniform Require Import Language FiniteTable Certificates Validation StandardLevel Selector.
From RankCountermodel Require Import Split.
Import FirstOrder FunctionalSyntax.
Local Abbreviation tower := FiniteCodes.tower.
Local Abbreviation pv N v i := (pi N (v i)).
Definition named N p := p = canonical (pi N p).
Lemma apart N p : pi N p<>N->named N p.
Proof. destruct p;unfold named,canonical,pi;congruence. Qed.

(** Divisibility is numerical in the index, scale and value. The packet
    itself occurs on the left of literal equality with a product. *)
Lemma row_spec N v c b i u (B:b<>10)(C:c<>10)
 (I:forall j,value N(set v 10 j)i=value N v i)(U:forall j,value N(set v 10 j)u=value N v u):
 holds N v (row(V c)(V b)i u) <->
 named N(v b) /\ entry (pv N v c)(pv N v b)(pi N(value N v i))(pi N(value N v u)).
Proof.
 cbn [row witness holds value factor index]. unfold leq,times,next,plus;cbn [canonical pi].
 setoid_rewrite I;setoid_rewrite U. unfold set;rewrite !Nat.eqb_refl,(proj2(Nat.eqb_neq _ _)B),(proj2(Nat.eqb_neq _ _)C).
 unfold entry,divisor,address,named.
 split.
 - intros [j [_ H]]. pose proof(f_equal (pi N) H) as E. cbn [pi canonical] in E.
   split;[now rewrite H|exists(pi N j);exact E].
 - intros [K [q E]]. exists(canonical q);split;[cbn [pi canonical];nia|].
   rewrite K at 1;f_equal;exact E.
Qed.
Local Ltac rows := rewrite row_spec by (first [discriminate|intros;reflexivity]).
Definition tab N (v:nat->point) c b i x := entry(pv N v c)(pv N v b)i x.

Lemma single_project N v c b (C:c=2 \/ c=4)(B:b=3 \/ b=5)(is_name:named N(v b))
 (H:holds N v(functional 6 7 8 (fun i x=>row(V c)(V b)i x)(V 1))):
 single(pv N v 1)(tab N v c b).
Proof.
 intros i x y I X Y A D.
 assert(E:canonical x=canonical y).
 { apply(H(canonical i) I (canonical x) X (canonical y) Y);split;
   destruct C as [-> | ->],B as [-> | ->];rows;auto. }
 now injection E.
Qed.
Lemma project_power N v :
 holds N v(increment power (fun a b=>Eq b(Plus a a))(V 9)(V 1))->
 follows(pv N v 1)(pv N v 9)(tab N v 2 3)(fun x y=>y=x+x).
Proof.
 intros H i I. assert(notlast:canonical i<>v 9)by(intro E;apply(f_equal(pi N))in E;cbn [canonical pi]in E;lia).
 destruct(H(canonical i)ltac:(unfold leq;cbn;lia)notlast)as [x [X [y [Y [A [B C]]]]]].
 exists(pi N x),(pi N y);repeat split;try assumption;unfold power in *.
 - apply row_spec in A;[exact(proj2 A)|discriminate|discriminate|intros;reflexivity|intros;reflexivity].
 - apply row_spec in B;[exact(proj2 B)|discriminate|discriminate|intros;reflexivity|intros;reflexivity].
 - exact(f_equal(pi N) C).
Qed.
Lemma project_rank N v :
 holds N v(increment rank rank_power (V 0)(V 1))->
 follows(pv N v 1)(pv N v 0)(tab N v 4 5)
   (fun x y=>x<=pv N v 9 /\ y<=pv N v 9 /\ tab N v 2 3 x y).
Proof.
 intros H i I. assert(notlast:canonical i<>v 0)by(intro E;apply(f_equal(pi N))in E;cbn [canonical pi]in E;lia).
 destruct(H(canonical i)ltac:(unfold leq;cbn;lia)notlast)as [x [X [y [Y [A [B [L [M C]]]]]]]].
 exists(pi N x),(pi N y);repeat split;try assumption;unfold rank,power in *.
 - apply row_spec in A;[exact(proj2 A)|discriminate|discriminate|intros;reflexivity|intros;reflexivity].
 - apply row_spec in B;[exact(proj2 B)|discriminate|discriminate|intros;reflexivity|intros;reflexivity].
 - apply row_spec in C;[exact(proj2 C)|discriminate|discriminate|intros;reflexivity|intros;reflexivity].
Qed.
Theorem checked_project N v (L:pv N v 9<=pv N v 1)(M:pv N v 0<=pv N v 1)(Z:1<=pv N v 1)
 (H:holds N v checked):
 named N(v 3) /\ named N(v 5) /\ pv N v 1=tower(S(pv N v 0)).
Proof.
 destruct H as [P [R [PB [RB [RE [PE [PS RS]]]]]]].
 unfold power,rank in PB,RB,RE,PE.
 apply row_spec in PB,RB,RE,PE;try discriminate;try(intros;reflexivity).
 destruct PB as [BP PB], RB as [BR RB]. split;[exact BP|split;[exact BR|]].
 pose(U:=single_project N v 2 3 (or_introl eq_refl)(or_introl eq_refl) BP P).
 pose(T:=single_project N v 4 5 (or_intror eq_refl)(or_intror eq_refl) BR R).
 pose(powers:=read_power _ _ _ L Z U PB(project_power N v PS)).
 destruct(read_rank _ _ _ _ _ M L T U RB (project_rank N v RS)powers _ (Nat.le_refl _)) as [B A].
 pose proof(T _ _ _ M L B(proj2 RE) A)as E.
 destruct(powers _ (Nat.le_refl _)) as [V J].
 pose proof(U _ _ _ L (Nat.le_refl _) V (proj2 PE) J)as F.
 change(pv N v 9=tower(pv N v 0))in E.
 change(pv N v 1=2^(pv N v 9))in F;now rewrite E in F.
Qed.
Theorem project N v (H:holds N v level_template):
 pv N v 1=tower(S(pv N v 0)).
Proof. destruct H as [[M [Z _]][a [b [c [d [l [L C]]]]]]];exact(proj2(proj2(checked_project _ _ L M Z C))). Qed.
Print Assumptions project.

Definition rectangle N v c b z f := forall i u,i<=z->u<=z->
 (tab N v c b i u <-> u=f i).
Lemma single_real N v c b z f (C:c=2 \/ c=4)(B:b=3 \/ b=5)(Z:pv N v 1=z)
 (R:rectangle N v c b z f)(avoid:forall i,i<=z->f i<>N):
 holds N v(functional 6 7 8 (fun i u=>row(V c)(V b)i u)(V 1)).
Proof.
 intros i I x X y Y [A D].
 destruct C as [-> | ->],B as [-> | ->];
 apply row_spec in A,D;try discriminate;try(intros;reflexivity).
 all:change(pi N i<=pv N v 1)in I;change(pi N x<=pv N v 1)in X;change(pi N y<=pv N v 1)in Y;
 rewrite Z in I,X,Y;
 pose proof(proj1(R _ _ I X)(proj2 A))as E;pose proof(proj1(R _ _ I Y)(proj2 D))as F;
 pose proof(avoid _ I)as clean;
 rewrite(apart N x ltac:(congruence)),(apart N y ltac:(congruence)),E,F;reflexivity.
Qed.
Lemma numeric_step N x k (no_copy:k<>N)(le:pi N x<=k)(different:x<>canonical k):pi N x<k.
Proof. destruct x as [j|];cbn [pi]in *;[destruct(Nat.eq_dec j k);[subst;contradiction|lia]|lia]. Qed.
Lemma power_avoid N (nonpower:forall i,N<>2^i) z (cap:z<>N) i : power_at z i<>N.
Proof. unfold power_at;destruct(Nat.min_spec z (2^i))as [[_ ->]|[_ ->]];congruence. Qed.
Lemma tower_avoid N (nonzero:N<>0)(nonpower:forall i,N<>2^i) i:tower i<>N.
Proof. destruct i;[cbn;congruence|apply not_eq_sym,nonpower]. Qed.
Lemma rank_avoid N (nonzero:N<>0)(nonpower:forall i,N<>2^i) z (cap:z<>N) i:rank_at z i<>N.
Proof. unfold rank_at;destruct(Nat.min_spec z (tower i))as [[_ ->]|[_ ->]];auto using tower_avoid. Qed.
Local Ltac put_row := unfold rank,power;rows;split;[reflexivity|].
Lemma make_power N v z l (Z:v 1=canonical z)(L:v 9=canonical l)(endval:z=2^l)(distinct:l<>N)
 (B:named N(v 3))(P:rectangle N v 2 3 z (power_at z)):
 holds N v(increment power (fun a b=>Eq b(Plus a a))(V 9)(V 1)).
Proof.
 intros j J H. change(pi N j<=pv N v 9)in J;change(j<>v 9)in H;rewrite L in J,H.
 pose(i:=pi N j);pose proof(numeric_step _ _ _ distinct J H)as A;fold i in A.
 assert(Q: l<z)by(rewrite endval;apply Nat.pow_gt_lin_r;lia).
 assert(X:2^i<=z)by(rewrite endval;apply Nat.pow_le_mono_r;lia).
 assert(Y:2^(S i)<=z)by(rewrite endval;apply Nat.pow_le_mono_r;lia).
 exists(canonical(2^i));split;[change(2^i<=pv N v 1);now rewrite Z|].
 exists(canonical(2^S i));split;[change(2^S i<=pv N v 1);now rewrite Z|].
 split;[|split].
 - unfold power;rows;split;[exact B|apply(P i (2^i));try lia;unfold power_at;rewrite Nat.min_r;lia].
 - unfold power;rows;split;[exact B|apply(P(S i)(2^S i));try lia;unfold power_at;rewrite Nat.min_r;lia].
 - change(canonical(2^S i)=canonical(2^i+2^i));f_equal;cbn;lia.
Qed.
Lemma height_le i:i<=tower i.
Proof. induction i;[cbn;lia|pose proof(FiniteCodes.tower_step i);lia]. Qed.
Lemma make_ranks N v m z (M:v 0=canonical m)(Z:v 1=canonical z)(L:v 9=canonical(tower m))
 (size:z=tower(S m))(distinct:m<>N)(bp:named N(v 3))(br:named N(v 5))
 (P:rectangle N v 2 3 z(power_at z))(R:rectangle N v 4 5 z(rank_at z)):
 holds N v (increment rank rank_power (V 0)(V 1)).
Proof.
 intros j J H. change(pi N j<=pv N v 0)in J;change(j<>v 0)in H;rewrite M in J,H.
 set(i:=pi N j). pose proof(numeric_step _ _ _ distinct J H)as A;fold i in A.
 assert(X:tower i<=tower m)by(apply FiniteCodes.tower_mono;lia).
 assert(Y:tower(S i)<=tower m)by(apply FiniteCodes.tower_mono;lia).
 pose proof(FiniteCodes.tower_step m)as T;pose proof(height_le m)as W.
 exists(canonical(tower i));split;[change(tower i<=pv N v 1);rewrite Z;cbn [pi canonical];lia|].
 exists(canonical(tower(S i)));split;[change(tower(S i)<=pv N v 1);rewrite Z;cbn [pi canonical];lia|].
 split;[|split].
 - unfold rank;rows;split;[exact br|apply(R i(tower i));try lia;unfold rank_at;rewrite Nat.min_r;lia].
 - unfold rank;rows;split;[exact br|apply(R(S i)(tower(S i)));try lia;unfold rank_at;rewrite Nat.min_r;lia].
 - split;[change(tower i<=pv N v 9);now rewrite L|]. split;[change(tower(S i)<=pv N v 9);now rewrite L|].
   unfold power;rows;split;[exact bp|apply(P(tower i)(tower(S i)));try lia].
   change(tower(S i)=Nat.min z(tower(S i)));rewrite Nat.min_r;lia.
Qed.

Theorem realize_apart N v m (nz:N<>0)(nonpower:forall i,N<>2^i)(apart_m:m<>N)
 (M:v 0=canonical m)(Z:v 1=canonical(tower(S m))):holds N v level_template.
Proof.
 pose(z:=tower(S m));fold z in Z;pose(l:=tower m).
 pose proof(height_le m)as W;pose proof(FiniteCodes.tower_step m)as T;fold z l in T.
 assert(Q:z<>N)by(apply tower_avoid;assumption).
 destruct(FiniteTable.encode z z(power_at z)(fun i _=>p_bounded z i))as [cp [bp P]].
 destruct(FiniteTable.encode z z(rank_at z)(fun i _=>t_bounded z i))as [cr [br R]].
 split.
 - split;[change(pv N v 0<=pv N v 1);rewrite M,Z;change(m<=z);unfold z;apply Nat.le_trans with (tower m);[apply height_le|apply Nat.lt_le_incl,FiniteCodes.tower_step]|].
   split;[change(1<=pv N v 1);rewrite Z;cbn [pi canonical];lia|].
   split;[apply Nat.le_refl|intros i _ j _;exact(Nat.le_ge_cases(pi N i)(pi N j))].
 - exists(canonical cp),(canonical bp),(canonical cr),(canonical br),(canonical l).
   split;[change(l<=pv N v 1);rewrite Z;cbn [pi canonical];lia|].
   repeat apply conj.
   + eapply single_real with (z:=z)(f:=power_at z);[auto|auto|change(pv N v 1=z);rewrite Z;reflexivity|exact P|].
     intros;apply power_avoid;assumption.
   + eapply single_real with (z:=z)(f:=rank_at z);[auto|auto|change(pv N v 1=z);rewrite Z;reflexivity|exact R|].
     intros;apply rank_avoid;assumption.
   + put_row;apply(P 0 1);try lia;unfold power_at;cbn [Nat.pow];rewrite Nat.min_r;lia.
   + put_row;apply(R 0 0);try lia;unfold rank_at;rewrite Nat.min_r;cbn;lia.
   + put_row;change(entry cr br(pv N v 0)l);rewrite M;apply(R m l);try(unfold l in *;lia).
     unfold rank_at;change(l=Nat.min z l);rewrite Nat.min_r;lia.
   + put_row;change(entry cp bp l(pv N v 1));rewrite Z;apply(P l z);try lia.
     change(z=Nat.min z z);rewrite Nat.min_id;reflexivity.
   + apply(make_power N _ z l);try reflexivity;[exact Z|apply tower_avoid;auto|exact P].
   + eapply(make_ranks N _ m z);try reflexivity;[exact M|exact Z|exact apart_m|exact P|exact R].
Qed.
Theorem realize N v m : N<>0->(forall i,N<>2^i)->m<N->
 v 0=canonical m->v 1=canonical(tower(S m))->holds N v level_template.
Proof. intros;apply (realize_apart N v m);auto;lia. Qed.
Print Assumptions realize_apart.

Lemma level_view N {n} (rho:Fin n->point)(m z:term n):
 sat N rho (Selector.level m z)<->
 holds N (fun i=>eval N rho(set(valuation m)1 z i)) level_template.
Proof. unfold Selector.level;apply expansion;reflexivity. Qed.
Theorem level_project N {n} (rho:Fin n->point)(m z:term n):
 sat N rho(Selector.level m z)->pi N(eval N rho z)=tower(S(pi N(eval N rho m))).
Proof. intro H;apply level_view in H;exact(project N _ H). Qed.
Theorem level_realize N {n} (rho:Fin n->point)(m z:term n) h:
 N<>0->(forall i,N<>2^i)->h<>N->eval N rho m=canonical h->
 eval N rho z=canonical(tower(S h))->sat N rho(Selector.level m z).
Proof. intros Z P H E F;apply level_view;exact(realize_apart N _ h Z P H E F). Qed.
Print Assumptions level_project.
Print Assumptions level_realize.

(** At a duplicated height the other representative passes the literal
    inequality in [increment]. It would take one more rank step at the
    numerical top, forcing the final capacity back below the last exponent. *)
Lemma top_separated N v (L:pv N v 9<=pv N v 1)(M:pv N v 0<=pv N v 1)
 (Z:1<=pv N v 1)(H:holds N v checked):
 forall alt,pi N alt=pv N v 0->alt=v 0.
Proof.
 destruct H as [P [R [PB [RB [RE [PE [PS RS]]]]]]].
 unfold power,rank in PB,RB,RE,PE.
 apply row_spec in PB,RB,RE,PE;try discriminate;try(intros;reflexivity).
 pose(U:=single_project N v 2 3 (or_introl eq_refl)(or_introl eq_refl)(proj1 PB)P).
 pose(T:=single_project N v 4 5 (or_intror eq_refl)(or_intror eq_refl)(proj1 RB)R).
 intros alt same. assert(dec:{alt=v 0}+{alt<>v 0})by(decide equality;apply Nat.eq_dec). destruct dec as [E|D];[exact E|exfalso].
 destruct(RS alt ltac:(change(pi N alt<=pv N v 0);lia) D)as [x [X [y [Y [A [_ [_ [Last C]]]]]]]].
 unfold rank,power in A,C;apply row_spec in A,C;try discriminate;try(intros;reflexivity).
 assert(K:tab N v 4 5(pv N v 0)(pi N x))by(rewrite <-same;exact(proj2 A)).
 pose proof(T _ _ _ M X L K(proj2 RE))as Ex.
 change(pi N x=pv N v 9)in Ex.
 assert(J:tab N v 2 3(pv N v 9)(pi N y))by(rewrite <-Ex;exact(proj2 C)).
 pose proof(U _ _ _ L Y(Nat.le_refl _)J(proj2 PE))as Ey.
 destruct(read_power _ _ _ L Z U(proj2 PB)(project_power N v PS) _ (Nat.le_refl _))as [V J'].
 pose proof(U _ _ _ L (Nat.le_refl _)V(proj2 PE)J')as endval.
 change(pi N y=pv N v 1)in Ey;change(pi N y<=pv N v 9)in Last.
 change(pv N v 1=2^(pv N v 9))in endval.
 assert(pv N v 9<2^(pv N v 9))by(apply Nat.pow_gt_lin_r;lia);lia.
Qed.
Theorem height_apart N v (H:holds N v level_template):pv N v 0<>N.
Proof.
 destruct H as [[M [Z _]][a [b [c [d [l [L C]]]]]]].
 pose proof(top_separated N _ L M Z C)as U.
 change(forall alt,pi N alt=pv N v 0->alt=v 0)in U.
 intros E;destruct(v 0)as [k|]eqn:rep.
 - specialize(U ghost);cbn [pi canonical ghost]in U,E;specialize(U ltac:(congruence));discriminate.
 - specialize(U(canonical N)eq_refl);discriminate.
Qed.
Theorem level_exact N {n} (rho:Fin n->point)(m z:term n)
 (nz:N<>0)(nonpower:forall i,N<>2^i):
 sat N rho(Selector.level m z) <->
 pi N(eval N rho m)<>N /\ eval N rho z=canonical(tower(S(pi N(eval N rho m)))).
Proof.
 split.
 - intro H;pose proof(level_project N rho m z H)as Z;apply level_view in H;split.
   + exact(height_apart N _ H).
   + rewrite(apart N (eval N rho z)ltac:(rewrite Z;apply tower_avoid;assumption)),Z;reflexivity.
 - intros [M Z];eapply level_realize;[exact nz|exact nonpower|exact M|apply apart,M|exact Z].
Qed.
Print Assumptions top_separated.
Print Assumptions level_exact.
