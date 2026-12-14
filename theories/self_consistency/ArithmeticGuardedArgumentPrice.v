(** Fixed arithmetic price of the actual paired worker, as a function of the
    original model's syntax and normal carriers and of its visible terms. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Ltac2 Require Import Ltac2.
From PTSrk.SelfConsistency Require Import ArithmeticGuardedWorkerRate ArithmeticTreeCodes ArithmeticTypedSourceReadbackHeight ArithmeticJointWorkerIteration ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds
 ArithmeticGuardedPriceTemplate ArithmeticProjectedBinderHeight ArithmeticGuardedArgumentSelection ArithmeticTypedSingleModelLimits ArithmeticTypedSingleSetup ArithmeticGuardedArgumentCarriers.
Module ArithmeticGuardedArgumentPrice.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation quote:=ArithmeticGuardedPriceTemplate.quote.
Lemma numeral_height k:height (ArithmeticTreeCodes.numeral k)=k.
Proof. ltac1:(induction k;cbn [ArithmeticTreeCodes.numeral height];congruence). Qed.
Definition pair_height a b:=let u:=Nat.max a b in let inner:=Nat.max 32 (5+u) in 2+Nat.max (2+inner) a.
Lemma packed x y a b:height x=a->height y=b->height (ArithmeticTreeCodes.pair_term x y)=pair_height a b.
Proof. ltac1:(intros <- <-;unfold ArithmeticTreeCodes.pair_term,pair_height;cbn [height];rewrite ?numeral_height,?Nat.max_id;reflexivity). Qed.
Local Opaque height iterate ArithmeticTreeCodes.numeral ArithmeticTreeCodes.pair_term ArithmeticJointWorkerIteration.rate.
Ltac2 rec price_measure (t:constr) cache :=
 match ArithmeticTypedSourceReadbackHeight.lookup_height t (cache.(contents)) with
 | Some p=>p
 | None=>
   let u:=eval hnf in $t in
   let found:=lazy_match! u with
   | ArithmeticJointWorkerIteration.rate => (constr:(400),constr:(eq_trans (f_equal height ArithmeticGuardedWorkerRate.numeric) (numeral_height 400)))
   | ArithmeticTreeCodes.numeral ?k =>
     let b:=eval vm_compute in $k in (b,constr:(numeral_height $k))
   | ArithmeticTreeCodes.pair_term ?x ?y =>
     let (a,p):=price_measure x cache in let (b,q):=price_measure y cache in
     let h:=eval vm_compute in (pair_height $a $b) in (h,constr:(packed $x $y $a $b $p $q))
   | iterate ?k ?x =>
     let (a,p):=price_measure x cache in let index:=eval hnf in $k in
     let (b,q):=lazy_match! index with
         |height ?z=>price_measure z cache
         |_=>let b:=eval vm_compute in $k in (b,constr:(eq_refl : $k=$b))
       end in
     let h:=eval vm_compute in ($b+$a) in
     (h,constr:(ArithmeticProjectedBinderHeight.iterated $k $x $b $a $q $p))
   | Add ?x ?y=>let (a,p):=price_measure x cache in let (b,q):=price_measure y cache in
     (eval vm_compute in (S (S (Nat.max $a $b))),constr:(ArithmeticTypedSourceReadbackHeight.sum_height $x $y $a $b $p $q))
   | Mul ?x ?y=>let (a,p):=price_measure x cache in let (b,q):=price_measure y cache in
     (eval vm_compute in (S (S (S (Nat.max $a $b)))),constr:(ArithmeticTypedSourceReadbackHeight.product_height $x $y $a $b $p $q))
   | Exp ?x=>let (a,p):=price_measure x cache in (constr:(S $a),constr:(ArithmeticTypedSourceReadbackHeight.exponent_height $x $a $p))
   | Succ ?x=>let (a,p):=price_measure x cache in (constr:(S $a),constr:(ArithmeticTypedSourceReadbackHeight.successor_height $x $a $p))
   | Var ?i=>(constr:(0),constr:(eq_refl : height (Var $i)=0))
   | Zero=>(constr:(0),constr:(eq_refl : height Zero=0))
   end in
   let (v,h):=found in let lab:=Fresh.in_goal @cost in
   Std.pose (Some lab) constr:(($h : height $t=$v));let proof:=Control.hyp lab in
   cache.(contents):=(t,v,proof)::cache.(contents);(v,proof)
 end.
Theorem height_quote:height quote=4781.
Proof. lazy_match! goal with [|-height ?t=_]=>let (_,p):=price_measure t {contents:=[]} in exact $p end. Qed.
End ArithmeticGuardedArgumentPrice.
Print Assumptions ArithmeticGuardedArgumentPrice.height_quote.
