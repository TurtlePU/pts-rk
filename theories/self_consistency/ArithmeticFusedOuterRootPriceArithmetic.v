(** Bound an arithmetic resource expression with shared subexpressions.
    Each arithmetic constructor contributes its existing tower estimate.
    The cache contains actual internal arithmetic proofs. *)
From Stdlib Require Import Arith.PeanoNat.
From Ltac2 Require Import Ltac2.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticExponentLaws ArithmeticTermTowerBounds
 ArithmeticTypedSourceReadbackHeight ArithmeticProjectedBinderHeight ArithmeticNeutralSquareHeights
 ArithmeticElementaryForwardSyntax ArithmeticFixedStandardReadback ArithmeticJointWorkerHelpers.
Module ArithmeticFusedOuterRootPriceArithmetic.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Definition level G B t k:=derives G (Le t (iterate k B)).
Definition plus G B x y i j (p:level G B x i) (q:level G B y j):level G B (Add x y) (2+Nat.max i j).
Proof. ltac1:(unfold level in *;rewrite iterate_add;apply sum_bound;
 [eapply transitive;[exact p|apply height_monotone,Nat.le_max_l]|eapply transitive;[exact q|apply height_monotone,Nat.le_max_r]]). Defined.
Definition times G B x y i j (p:level G B x i) (q:level G B y j):level G B (Mul x y) (3+Nat.max i j).
Proof. ltac1:(unfold level in *;rewrite iterate_add;apply product_bound;
 [eapply transitive;[exact p|apply height_monotone,Nat.le_max_l]|eapply transitive;[exact q|apply height_monotone,Nat.le_max_r]]). Defined.
Definition next G B x i (p:level G B x i):level G B (Succ x) (S i).
Proof. ltac1:(eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact p|apply ArithmeticExponentLaws.lower]). Defined.
Definition exponential G B x i (p:level G B x i):level G B (Exp x) (S i).
Proof. ltac1:(apply ArithmeticExponentLaws.monotone;exact p). Defined.
Definition iterated G B x k i j (eq:k=j) (p:level G B x i):level G B (iterate k x) (j+i).
Proof. ltac1:(unfold level in *;rewrite <-eq,iterate_add;apply monotone;exact p). Defined.
Local Opaque height iterate.
Lemma helper_index:ArithmeticJointWorkerHelpers.height=227.
Proof. unfold ArithmeticJointWorkerHelpers.height;lazy_match! goal with [|-height ?t=_] =>
 let (_,p):=ArithmeticProjectedBinderHeight.measure_iterates t {contents:=[]} in exact $p end. Qed.

Ltac2 index k :=
 lazy_match! k with
 | ArithmeticFixedStandardReadback.fixed_height =>(constr:(552),constr:(ArithmeticProjectedBinderHeight.readback_cost))
 | ArithmeticElementaryForwardSyntax.fixed_height =>(constr:(1706),constr:(ArithmeticNeutralSquareHeights.forward))
 | ArithmeticJointWorkerHelpers.height =>(constr:(227),constr:(helper_index))
 | _=>let n:=eval vm_compute in $k in (n,constr:(eq_refl : $k=$n)) end.
Ltac2 rec certify g b t cache :=
 match ArithmeticTypedSourceReadbackHeight.lookup_height t (cache.(contents)) with
 | Some v=>v
 | None=>
   let root:=eval hnf in $t in
   let pair:=lazy_match! root with
   | Zero=>(constr:(0),constr:(zero $g $b))
   | iterate ?k ?x =>let (a,p):=certify g b x cache in let (j,q):=index k in
      (eval vm_compute in ($j+$a),constr:(iterated $g $b $x $k $a $j $q $p))
   | Succ ?x=>let (a,p):=certify g b x cache in (constr:(S $a),constr:(next $g $b $x $a $p))
   | Exp ?x=>let (a,p):=certify g b x cache in (constr:(S $a),constr:(exponential $g $b $x $a $p))
   | Add ?x ?y=>let (a,p):=certify g b x cache in let (d,q):=certify g b y cache in
      (eval vm_compute in (2+Nat.max $a $d),constr:(plus $g $b $x $y $a $d $p $q))
   | Mul ?x ?y=>let (a,p):=certify g b x cache in let (d,q):=certify g b y cache in
      (eval vm_compute in (3+Nat.max $a $d),constr:(times $g $b $x $y $a $d $p $q))
   | _ => match ArithmeticTypedSourceReadbackHeight.lookup_height root (cache.(contents)) with
        | Some v => v
        | None => Message.print (Message.of_constr root); Control.throw Match_failure
        end
   end in let (n,h):=pair in let name:=Fresh.in_goal @resource in
   Std.pose (Some name) constr:(($h : level $g $b $t $n));
   let h:=Control.hyp name in cache.(contents):=(t,n,h)::cache.(contents);(n,h)
 end.
Ltac2 pay g b t cap items :=
 let (_,p):=certify g b t {contents:=items} in
 let n:=lazy_match! Constr.type p with | level _ _ _ ?k => k end in
 let le:=constr:((proj1 (Nat.leb_le $n $cap)) eq_refl) in
 exact (transitive $g _ _ _ $p (height_monotone $n $cap $le $g $b)).
End ArithmeticFusedOuterRootPriceArithmetic.
Print Assumptions ArithmeticFusedOuterRootPriceArithmetic.helper_index.
