From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From AppendixA Require FiniteCodes.
From Uniform Require Import Language FiniteTable Certificates GroundLogic RowProof Selector.
Import FirstOrder FunctionalSyntax.
Local Abbreviation tower:=FiniteCodes.tower.
Local Ltac row := apply yes;[lia|lia|stable|stable|].
Definition power_at cap i:=Nat.min cap (2^i).
Definition rank_at cap i:=Nat.min cap (tower i).
Lemma p_bounded cap i:power_at cap i<=cap.
Proof. apply Nat.le_min_l. Qed.
Lemma t_bounded cap i:rank_at cap i<=cap.
Proof. apply Nat.le_min_l. Qed.
Lemma powers v (cap:=v 1) (last:=v 9) (L:2^last=cap)
 (P:represents v 2 3 cap (power_at cap)):
 proves v(increment power (fun a b=>Eq b(Plus a a))(V 9)(V 1)).
Proof.
 apply bounded_intro;[discriminate|intros i H].
 destruct(Nat.eq_dec i last)as [E|N].
 - apply vacuous,entails_not_not,eq_yes;exact E.
 - assert(H1:2^i<=cap)by(rewrite <-L;apply Nat.pow_le_mono_r;lia).
   assert(H2:2^S i<=cap)by(rewrite <-L;apply Nat.pow_le_mono_r;lia).
   assert(small:last<cap) by(rewrite <-L;apply Nat.pow_gt_lin_r;lia).
   apply consequent,(put _ _ _ (2^i)),both;[apply le_yes;exact H1|].
   apply(put _ _ _ (2^S i)),both;[apply le_yes;exact H2|].
   apply both;[row;apply (P i (2^i));try lia;unfold power_at;rewrite Nat.min_r;lia|].
   apply both;[row;apply(P(S i)(2^S i));try lia;unfold power_at;rewrite Nat.min_r;lia|].
   apply eq_yes;cbn [value];change(2^S i=2^i+2^i);cbn;lia.
Qed.
Lemma rank_steps v m (cap:=v 1)(last:=v 9)(A:v 0=m)(L:last=tower m)(Z:cap=tower(S m))
 (P:represents v 2 3 cap(power_at cap))(R:represents v 4 5 cap(rank_at cap)):
 proves v(increment rank rank_power (V 0)(V 1)).
Proof.
 apply bounded_intro;[discriminate|intros i H];destruct(Nat.eq_dec i m)as [E|N].
 - apply vacuous,entails_not_not,eq_yes;change(i=v 0);lia.
 - assert(H1:tower i<=cap)by(rewrite Z;apply FiniteCodes.tower_mono;lia).
   assert(H2:tower(S i)<=cap)by(rewrite Z;apply FiniteCodes.tower_mono;lia).
   pose proof(FiniteCodes.tower_step i)as step.
   assert(Small: S i<=cap).
   { assert(C:forall j,j<=tower j)by(induction j;[cbn;lia|pose proof(FiniteCodes.tower_step j);lia]).
     specialize(C (S i));lia. }
   apply consequent,(put _ _ _ (tower i)),both;[apply le_yes;exact H1|].
   apply(put _ _ _ (tower(S i))),both;[apply le_yes;exact H2|].
   apply both;[row;apply(R i (tower i));try lia;unfold rank_at;rewrite Nat.min_r;lia|].
   apply both;[row;apply(R(S i)(tower(S i)));try lia;unfold rank_at;rewrite Nat.min_r;lia|].
   apply both;[apply le_yes;change(tower i<=last);rewrite L;apply FiniteCodes.tower_mono;lia|].
   apply both;[apply le_yes;change(tower(S i)<=last);rewrite L;apply FiniteCodes.tower_mono;lia|].
   row;apply(P(tower i)(tower(S i)));try lia.
   unfold power_at;change(tower(S i)=Nat.min cap(tower(S i)));rewrite Nat.min_r;lia.
Qed.
Theorem level_at v (m:=v 0)(cap:=v 1)(Z:cap=tower(S m)):proves v level_template.
Proof.
 pose proof(FiniteCodes.tower_step m)as lt. assert(L:tower m<=cap)by lia.
 assert(M:m<=cap).
 { assert(C:forall j,j<=tower j)by(induction j;[cbn;lia|pose proof(FiniteCodes.tower_step j);lia]).
   specialize(C m);lia. }
 apply both.
 { unfold capacity;repeat apply both.
   - apply le_yes;exact M.
   - apply le_yes;change(1<=cap);lia.
   - apply le_yes;reflexivity.
   - apply bounded_intro;[discriminate|intros i I]. apply bounded_intro;[discriminate|intros j J].
     destruct(Nat.le_ge_cases i j);[apply either_l|apply either_r];apply le_yes;assumption. }
 destruct(encode cap cap (power_at cap)(fun i _=>p_bounded cap i))as [cp [bp P]].
 destruct(encode cap cap (rank_at cap)(fun i _=>t_bounded cap i))as [cr [br R]].
 apply(put _ _ _ cp),(put _ _ _ bp),(put _ _ _ cr),(put _ _ _ br),(put _ _ _ (tower m)),both.
 - apply le_yes;exact L.
 - repeat apply both.
   + eapply(fun_check _ 2 3 (power_at cap));[auto|auto|exact P].
   + eapply(fun_check _ 4 5 (rank_at cap));[auto|auto|exact R].
   + row;apply(P 0 1);try lia;unfold power_at;cbn [Nat.pow];rewrite Nat.min_r;lia.
   + row;apply(R 0 0);try lia;unfold rank_at;rewrite Nat.min_r;cbn;lia.
   + row;apply(R m(tower m));try lia;unfold rank_at;rewrite Nat.min_r;lia.
   + row;apply(P(tower m)cap);try lia;unfold power_at;change(cap=Nat.min cap(tower(S m)));rewrite <-Z,Nat.min_id;reflexivity.
   + apply powers;[change(tower(S m)=cap);lia|exact P].
   + eapply(rank_steps _ m);try reflexivity;[exact Z|exact P|exact R].
Qed.
Theorem standard n G m : @derives n G (level(numeral m)(numeral(tower(S m)))).
Proof.
 pose(v:=set(set(set(fun _=>0)0 m)11 m)1(tower(S m))).
 pose(D:=level_at v eq_refl n G).
 eapply eq_ind_r;[exact D|apply fm_ext;intro i;unfold v,valuation,empty,set,names;
 destruct (i=?1),(i=?11),(i=?0);reflexivity].
Qed.
Print Assumptions standard.
