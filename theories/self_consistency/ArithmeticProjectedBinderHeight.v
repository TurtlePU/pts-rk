(** Exact fixed height of the reused typing-offset output. Some constituent
    bounds iterate an exponential a number of times described by another
    closed height expression. Reuse the measured height for that index. *)
From Ltac2 Require Import Ltac2.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticTermTowerBounds ArithmeticTypedSourceReadbackHeight ArithmeticProjectedBinderBudget ArithmeticFixedStandardReadback.
Module ArithmeticProjectedBinderHeight.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Lemma iterated k x a b : k=a -> height x=b -> height (iterate k x)=a+b.
Proof. ltac1:(intros -> <-;induction a;cbn [iterate height Nat.add];[reflexivity|f_equal;assumption]). Qed.
Local Opaque iterate height.
Ltac2 rec measure_iterates (t:constr) cache :=
 match ArithmeticTypedSourceReadbackHeight.lookup_height t (cache.(contents)) with
 | Some p => p
 | None =>
   let u:=eval hnf in $t in
   lazy_match! u with
   | iterate ?k ?x =>
     let (a,p):=measure_iterates x cache in let index:=eval hnf in $k in
     let (b,q):=lazy_match! index with
       | height ?z => measure_iterates z cache
       | _ => let n:=eval vm_compute in $k in (n,constr:(eq_refl : $k=$n))
       end in
     let v:=eval vm_compute in ($b+$a) in
     let label:=Fresh.in_goal @iterated_height in
     Std.pose (Some label) constr:((iterated $k $x $b $a $q $p : height $t=$v));
     let proof:=Control.hyp label in cache.(contents):=(t,v,proof)::cache.(contents);(v,proof)
   | Add ?x ?y => let _:=measure_iterates x cache in let _:=measure_iterates y cache in ArithmeticTypedSourceReadbackHeight.measure t cache
   | Mul ?x ?y => let _:=measure_iterates x cache in let _:=measure_iterates y cache in ArithmeticTypedSourceReadbackHeight.measure t cache
   | Exp ?x => let _:=measure_iterates x cache in ArithmeticTypedSourceReadbackHeight.measure t cache
   | Succ ?x => let _:=measure_iterates x cache in ArithmeticTypedSourceReadbackHeight.measure t cache
   | _ => ArithmeticTypedSourceReadbackHeight.measure t cache
   end
 end.
Lemma readback_cost : ArithmeticFixedStandardReadback.fixed_height=552.
Proof. unfold ArithmeticFixedStandardReadback.fixed_height.
 lazy_match! goal with [|-height ?t=_]=>let (_,p):=ArithmeticProjectedBinderHeight.measure_iterates t {contents:=[]} in exact $p end.
Qed.
Theorem cost_exact : ArithmeticProjectedBinderBudget.cost=729.
Proof. unfold ArithmeticProjectedBinderBudget.cost.
 lazy_match! goal with [|- height ?t = _] =>
  let (_,p):=measure_iterates t {contents:=[]} in exact $p end.
Qed.
Theorem price_exact v : ArithmeticProjectedBinderBudget.price (ArithmeticProjectedBinderBudget.base v)=iterate 1119 v.
Proof. ltac1:(unfold ArithmeticProjectedBinderBudget.price,ArithmeticProjectedBinderBudget.base;rewrite cost_exact;exact (eq_sym (iterate_add 729 390 v))). Qed.
End ArithmeticProjectedBinderHeight.
Print Assumptions ArithmeticProjectedBinderHeight.price_exact.
