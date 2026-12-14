(** The old Rule row supplies object equalities for all seven coordinates.
    Carry the deletion request and its initialized operand across them. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFusedSymbolicVectorClock ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptProbeTelescope Require ClockEquality.
From ManuscriptDeletionWalk Require Invariant.
From ManuscriptDeletionReach Require Request.
From ManuscriptReachInduction Require State.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic.
Local Abbreviation val := ArithmeticFusedSymbolicVectorClock.value.
Local Abbreviation assign := ArithmeticFusedSymbolicVectorClock.assignment.
Definition service (p x w:env) := And(Invariant.inputs p x w)(Request.test State.formula p x w).
Definition template := service(fun i=>Var(23+i))Var(fun i=>Var(7+i)).
Lemma literal p x w:val 7 template(assign 16 p w)x=service p x w.
Proof.
 unfold val,template,service,Invariant.inputs;cbn [subst_formula].
 rewrite Invariant.request_sub,Request.test_sub.
 unfold Invariant.credit;cbn [subst_formula];rewrite ArithmeticTermTowerBounds.iterate_subst.
 apply (f_equal2 And).
 - reflexivity.
 - apply Request.test_ext.
   + intro i;change(assign 7 (assign 16 p w)x(23+i)=p i).
     unfold assign;replace (23+i <? 7) with false by (symmetry;apply Nat.ltb_ge;lia).
     replace (23+i-7 <? 16) with false by (symmetry;apply Nat.ltb_ge;lia).
     replace (23+i-7-16) with i by lia;reflexivity.
   + intros i hi;change(assign 7 (assign 16 p w)x i=x i).
     unfold assign at 1;rewrite (proj2(Nat.ltb_lt i 7)hi);reflexivity.
   + intros i hi;change(assign 7 (assign 16 p w)x(7+i)=w i).
     unfold assign;replace (7+i <? 7) with false by (symmetry;apply Nat.ltb_ge;lia).
     replace (7+i-7) with i by lia;rewrite (proj2(Nat.ltb_lt i 16)hi);reflexivity.
Qed.
Lemma move G p x y w (fields:forall i,i<7->derives G(Eq(x i)(y i)))(old:derives G(service p x w)):
 derives G(service p y w).
Proof. rewrite <-literal in old|-*;exact(ClockEquality.transfer _ _ _ _ _ _ fields old). Qed.
Lemma renamed p x w f : rename_formula f(service p x w)=
 service(mapped(rename_term f)p)(mapped(rename_term f)x)(mapped(rename_term f)w).
Proof. unfold service,Invariant.inputs;cbn [rename_formula];rewrite Invariant.request_ren,Invariant.credit_ren,Request.test_ren;reflexivity. Qed.
