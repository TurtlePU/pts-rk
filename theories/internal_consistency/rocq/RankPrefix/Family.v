(** Install the codes of a whole finite list of numerical filters on one
    domain. The two visible arguments are the base set and the parameter. *)
From Stdlib Require Import Lists.List Lia.
From RankSep Require Import Rules Mask Edges Domain Singleton.
From RankMeet Require Import Rows Least.
From RankPrefix Require Bank Policy Collect.
Import ListNotations.
Definition menu (ps:list Policy.pattern):=map Policy.clause ps.
Definition realized p:=witness 4(Uniform.Language.V 2)(ex 5(meet(named true 4 5)(Policy.exact_bits p))).
Theorem install ps p (selected:In p ps):
 seq (Bank.condition(menu ps))[named true 2 3](realized p).
Proof.
 set(C:=Bank.condition(menu ps)).
 apply(open_at C _ 4 (meet(leq 4 2)(Policy.exact_bits p))).
 - cbn [realized witness Policy.exact_bits Policy.required existsb free
    UniformTarget.Cut.in_term leq bin named covered unary digit Nat.eqb];
   rewrite(Policy.scoped p 4 6 0 ltac:(discriminate) ltac:(discriminate));reflexivity.
 - exact(Policy.collect p (menu ps)(in_map _ _ _ selected)).
 - apply(have C _ (leq 4 2));[apply(left _ _ _(Policy.exact_bits p));hyp|].
   apply(open_at C _ 5 (named true 4 5)).
   + cbn [realized witness Policy.exact_bits Policy.required existsb free
      UniformTarget.Cut.in_term leq bin named covered unary digit Nat.eqb];
     rewrite(Policy.scoped p 5 6 0 ltac:(discriminate) ltac:(discriminate));reflexivity.
   + inherited(Collect.rank_at(menu ps)).
   + apply give,pair;[hyp|apply give,pair;[hyp|apply(right _ _(leq 4 2));hyp]].
Qed.
Print Assumptions install.
