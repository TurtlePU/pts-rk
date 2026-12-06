(** Object-EA packing for a bit row indexed by physical addresses. B is
    an inclusive bound on addresses, not a hierarchy height. *)
From Stdlib Require Import Lists.List Setoid Morphisms Ring.
From Hw Require Export Hilbert HSetSemantics EAModelCompleteness.
From Pi1Limits Require Export FiniteCostPackAddress.
Import ListNotations.
Open Scope pack_scope.
Unset Implicit Arguments.

Definition period_bound {M}(B:@expr M):=power(B*B).
Definition payload_bound {M}(B:@expr M):=power((B+1)*factor(period_bound B)B).
Definition pack_test :=
 some(exp2(mul(Var 0)(Var 0)))
  (some(exp2(mul(add(Var 1)one)(t_factor(exp2(mul(Var 1)(Var 1)))(Var 1))))
    (both(order one(Var 1))
     (every(Var 2)(equiv(dbound(t_factor(Var 2)(Var 0))(Var 1))(bit(Var 0)(Var 4)))))).
Definition sentence:=All(All(formula_of pack_test)).
Lemma formed:formula_wf TEA sentence=true /\ closed sentence=true /\ delta0b TEA(formula_of pack_test)=true.
Proof. repeat split;reflexivity. Qed.

Section Models.
Context {M:ea_rel_structure}(classic:h_classical)(hm:er_model M).
Add Ring cheap_semiring : (semiring classic hm).
Local Abbreviation E:=(@expr M).
Theorem from_bits (B bits:E):
 exists c payload, c<=period_bound B /\ payload<=payload_bound B /\ 1<=c /\
 forall i,i<=B -> (divides(factor c i)payload <-> member i bits).
Proof.
 destruct(period classic hm B)as [c [cp mult]].
 destruct(payload classic hm B c bits mult)as [b [bp seen]].
 exists c,b;split;[exact cp|split;[|split;[apply mult|exact seen]]].
 eapply(trans classic hm);[exact bp|]. apply exp_mon;try assumption.
 setoid_rewrite(succ_plus hm B). apply mul_mono;try assumption;[apply refl;assumption|].
 unfold factor;apply add_mono;try assumption;[apply mul_mono;try assumption|];apply refl;assumption.
Qed.
End Models.

Theorem deduction (classic:h_classical):Provable TEA sentence.
Proof.
 apply(@ea_model_semantic_completeness classic);[apply formed|apply formed|].
 intros M hm rho bits B.
 set(env:=push(lit B)(push(lit bits)(fun i=>lit(rho i)))).
 apply(proj1(sound classic hm pack_test env (er_extend M B(er_extend M bits rho))
   ltac:(intros [|[|i]];apply er_eq_refl,er_model_algebra,hm))).
 destruct(from_bits classic hm (lit B)(lit bits))as [c [b [cp [bp [pos seen]]]]].
 exists c;split;[exact cp|exists b;split;[exact bp|split;[exact pos|]]].
 intros i si;change ((exists q,q<=b /\ b==factor c i*q) <-> member i(lit bits)).
 rewrite(bounded_div classic hm _ _ (factor_pos classic hm c i));apply seen,si.
Qed.
Print Assumptions from_bits.
Print Assumptions deduction.
