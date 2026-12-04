(** Retain the rank inequality proved by numerical interval partition, so a subset stays in the same capped interpretation as its base. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformTarget Require Cut.
From ModelSelection Require Search.
From RankSep Require Import Rules Mask Edges Domain Filter Singleton.
From RankMeet Require Import Rows Least Finite Endpoint.
From RankPrefix Require Bank SearchBank Trim Policy Patterns.
From RankPrefix Require Family.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation lhs u := (conjunction_left _ _ _ _ u).
Local Abbreviation rhs u := (conjunction_right _ _ _ _ u).
Section RankWindow.
Variable menu:list form.
Local Abbreviation D := (Bank.condition menu).
Local Ltac freshEvidence e H P:=constr:(mem D H P ltac:(cbn;tauto) _ e).
Lemma rank_at:seq D[leq 4 2;named true 2 3](ex 5(meet(named true 4 5)(leq 5 3))).
Proof.
 openw 32 (meet Trim.paid(Trim.small 3));[apply(right _ _ (bin Name(V 2)(V 3)));hyp|].
 openw 5 Filter.pair_rank.
 - intros n e;match goal with |-derives(map _ ?H)_=>
    let v:=freshEvidence e H (named true 2 3) in pose(nm:=v);
    let v:=freshEvidence e H (leq 4 2) in pose(le:=v);
    let v:=freshEvidence e H (meet Trim.paid(Trim.small 3)) in pose(t:=v) end.
   rewrite Bank.read_name in nm by discriminate.
   pose(na:=Domain.original _ true _ _ (Bank.original _ _ _ _ nm)).
   pose(xh:=Cut.below_twice _ _ _ _ (RankCut.Geometry.order_rank _ _ _ na)(RankExt.Endpoint.band_bound _ _ _ na)le).
   exact(partition _ _ _ _ (lhs(lhs t))(Cut.below_twice _ _ _ _(Edges.good _ _ (lhs(lhs t)))(rhs t)xh)(rhs t)(rhs(lhs(lhs na)))xh).
 - apply give;intros n e;match goal with |-derives(map _ ?H)_=>
    let v:=freshEvidence e H (named true 2 3) in pose(nm:=v);
    let v:=freshEvidence e H (leq 4 2) in pose(le:=v);let v:=freshEvidence e H Filter.pair_rank in pose(rk:=v) end.
   rewrite Bank.read_name in nm by discriminate;apply conjunction_intro;[rewrite Bank.read_name by discriminate|exact(lhs rk)].
   pose(prev:=Bank.original _ _ _ _ nm);pose(na:=Domain.original _ true _ _ prev).
   pose(xh:=Cut.below_twice _ _ _ _ (RankCut.Geometry.order_rank _ _ _ na)(RankExt.Endpoint.band_bound _ _ _ na)le).
   apply conjunction_intro;[exact(lhs(Domain.transfer _ true _ _ _ _ prev(rhs rk)xh(lhs rk)))|
    exact(Bank.inherit _ _ _ _ (rhs nm)(lhs rk))].
Qed.
End RankWindow.

Definition realized p:=witness 4(Uniform.Language.V 2)(ex 5(meet(meet(named true 4 5)(leq 5 3))(Policy.exact_bits p))).
Theorem install ps p (selected:In p ps):
 seq (Bank.condition(RankPrefix.Family.menu ps))[named true 2 3](realized p).
Proof.
 set(C:=Bank.condition(RankPrefix.Family.menu ps)).
 apply(open_at C _ 4 (meet(leq 4 2)(Policy.exact_bits p))).
 - cbn [realized witness Policy.exact_bits Policy.required existsb free
    UniformTarget.Cut.in_term leq bin named covered unary digit Nat.eqb];
   rewrite(Policy.scoped p 4 6 0 ltac:(discriminate) ltac:(discriminate));reflexivity.
 - exact(Policy.collect p (RankPrefix.Family.menu ps)(in_map _ _ _ selected)).
 - apply(have C _ (leq 4 2));[apply(left _ _ _(Policy.exact_bits p));hyp|].
   apply(open_at C _ 5 (meet(named true 4 5)(leq 5 3))).
   + cbn [realized witness Policy.exact_bits Policy.required existsb free
      UniformTarget.Cut.in_term leq bin named covered unary digit Nat.eqb];
     rewrite(Policy.scoped p 5 6 0 ltac:(discriminate) ltac:(discriminate));reflexivity.
   + inherited(rank_at(RankPrefix.Family.menu ps)).
   + apply give,pair;[hyp|apply give,pair;[hyp|apply(right _ _(leq 4 2));hyp]].
Qed.
Print Assumptions install.
