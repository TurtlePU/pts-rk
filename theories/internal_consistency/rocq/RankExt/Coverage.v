(** Pay the lower-rank and complete-rank obligations at every standard
    interval, including symbolic indices bounded by that interval. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From AppendixA Require FiniteCodes.
From Robinson Require Import FiniteFold.
From UniformTest Require Order.
From UniformLogic Require StandardCapacity.
From RankWitness Require StandardBits.
From HierarchyTest Require Graphs Numerals Readback.
From ModelChoice Require Virtual Moves.
From ClosedCut Require Stopped.
From RankCut Require Arithmetic Standard.
From RankExt Require Import Bridge Bits.
Import FirstOrder FunctionalSyntax ListNotations.
Local Notation "'num' x" := (numeral x) (at level 10).
Local Abbreviation rk := Readback.rank.
Local Abbreviation lhs x := (conjunction_left _ _ _ _ x).
Local Abbreviation rhs x := (conjunction_right _ _ _ _ x).
Lemma full_bit {n} G i a (same:a=rk a)(found:@derives n G(located(num i)(num(rk a)))):
 derives G(Graphs.bit(num i)(num a)).
Proof.
 destruct(Nat.testbit a i)eqn:B;[apply StandardBits.bit_ground,B|apply source_ex_falso].
 assert(bad:rk a<=rk i).
 { destruct(Nat.lt_ge_cases (rk i)(rk a));auto.
   assert(hit:FiniteCodes.member i a) by(apply Readback.tier_member;auto).
   unfold FiniteCodes.member in hit;congruence. }
 eapply existential_elim;[exact found|].
 match goal with |-derives (?M::?J)_=>pose proof(here_rule J M)as row;pose(D:=M::J)end.
 change(derives D (conjunction(Arithmetic.name (trename fsucc(num i))(variable fzero))
   (Order.member(variable fzero)(trename fsucc(num(rk a))))))in row;
 rewrite !rename_numeral in row.
 pose(eq:=Numerals.decode _ i _ (lhs(lhs(lhs(lhs row))))).
 pose(lo:=rhs row).
 pose(F:=Order.member (@variable (S(S n)) fzero)(num(rk a))).
 assert(inst:forall t,instantiate F t=Order.member t(num(rk a)))by(intro;unfold instantiate,F;rewrite Arithmetic.lt_sub,subst_numeral;reflexivity).
 assert(lt:derives D (Order.member(num(rk i))(num(rk a)))).
 { rewrite <-(inst(num(rk i)));eapply equality_replace;[exact eq|rewrite inst;exact lo]. }
 destruct(Nat.eq_dec(rk i)(rk a))as[id|ne].
 - eapply implication_elim;[exact(rhs lt)|rewrite id;apply equality_refl].
 - eapply implication_elim;[apply(above_bound _ (rk i)(rk a));lia|exact(lhs lt)].
Qed.
Lemma numeric_at {n} G i a (cl:@derives n G(Virtual.closed Stopped.law)):
 derives G(conjunction(active(num i)(num a)(num(rk a)))(complete(num i)(num a)(num(rk a)))).
Proof.
 apply conjunction_intro.
 - apply implication_intro;destruct(Nat.testbit a i)eqn:B.
   + apply(location _ _(num(rk i)));[apply Standard.admitted,under,cl|].
     apply(Order.named_member _ _ (rk i));[apply equality_refl|exact(proj1(proj1(Readback.tier_member _ _)B))].
   + apply source_ex_falso;eapply implication_elim;[apply(absent _ i a);unfold FiniteCodes.member;congruence|apply here_rule].
 - apply implication_intro,implication_intro;destruct(Nat.eq_dec a(rk a))as[id|ne].
   + apply full_bit;[exact id|apply here_rule].
   + apply source_ex_falso;eapply implication_elim;[exact(theory _ _ _ (ax_neq _ _ ne))|apply under,here_rule].
Qed.
Theorem interval {n} G a c (cl:@derives n G(Virtual.closed Stopped.law)):
 derives G(accounted(num a)(num(rk a))(num c)).
Proof.
 eapply implication_elim;[|exact cl];apply implication_intro,universal_intro,implication_intro;rewrite !rename_numeral.
 pose(P:=fun n (t:term n)=>conjunction(active t(num a)(num(rk a)))(complete t(num a)(num(rk a)))).
 pose(F:=P (S(S n))(variable fzero)).
 assert(inst:forall t,instantiate F t=P _ t)by(intro;unfold F,P,instantiate;cbn[fsubst];rewrite act_sub,full_sub,!subst_numeral;reflexivity).
 match goal with |-derives ?J _=>change(derives J (P (S n)(variable fzero)))end;rewrite <-(inst(variable fzero)).
 apply(bound_instance _ c);[apply here_rule|intros i _;rewrite inst;apply numeric_at,under].
 change(derives (frename fsucc(Virtual.closed Stopped.law)::map(frename fsucc)G)(Virtual.closed Stopped.law)).
 rewrite Virtual.closed_ren;apply here_rule.
Qed.
Print Assumptions interval.
