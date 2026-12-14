(** Exact height of the application and singleton readback carrier.
    Shared subexpressions of the resource term recur many times. Reuse
    their proved heights when building the ordinary Rocq equality proof. *)
From Stdlib Require Import Arith.PeanoNat.
From Ltac2 Require Import Ltac2.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticTermTowerBounds ArithmeticTypedSourceReadbackBudget.
Module ArithmeticTypedSourceReadbackHeight.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Lemma sum_height x y a b : height x=a -> height y=b -> height (Add x y)=S(S(Nat.max a b)).
Proof. intros Ha Hb. cbn [height]. rewrite Ha,Hb. reflexivity. Qed.
Lemma product_height x y a b : height x=a -> height y=b -> height (Mul x y)=S(S(S(Nat.max a b))).
Proof. intros Ha Hb. cbn [height]. rewrite Ha,Hb. reflexivity. Qed.
Lemma exponent_height x a : height x=a -> height (Exp x)=S a.
Proof. intros Ha. cbn [height]. rewrite Ha. reflexivity. Qed.
Lemma successor_height x a : height x=a -> height (Succ x)=S a.
Proof. intros Ha. cbn [height]. rewrite Ha. reflexivity. Qed.
Ltac2 rec lookup_height (t:constr) xs :=
 match xs with
 | [] => None
 | p :: rest => let (u,z,h) := p in if Constr.equal t u then Some (z,h) else lookup_height t rest
 end.
Ltac2 rec measure (t:constr) c :=
 match lookup_height t (c.(contents)) with
 | Some p => p
 | None =>
   let u := eval hnf in $t in
   let pair := lazy_match! u with
   | Var ?i => (constr:(0),constr:(eq_refl : height (Var $i)=0))
   | Zero => (constr:(0),constr:(eq_refl : height Zero=0))
   | Succ ?x => let (a,p) := measure x c in (constr:(S $a),constr:(successor_height $x $a $p))
   | Exp ?x => let (a,p) := measure x c in (constr:(S $a),constr:(exponent_height $x $a $p))
   | Add ?x ?y => let (a,p) := measure x c in let (b,q) := measure y c in
     (eval vm_compute in (S (S (Nat.max $a $b))),constr:(sum_height $x $y $a $b $p $q))
   | Mul ?x ?y => let (a,p) := measure x c in let (b,q) := measure y c in
     (eval vm_compute in (S (S (S (Nat.max $a $b)))),constr:(product_height $x $y $a $b $p $q))
   end in
   let (v,h) := pair in let name := Fresh.in_goal @height_step in
   let proof := constr:(($h : height $t=$v)) in Std.pose (Some name) proof;
   let proof := Control.hyp name in c.(contents):=(t,v,proof)::c.(contents); (v,proof)
 end.
Theorem cost_exact : ArithmeticTypedSourceReadbackBudget.cost=615.
Proof. unfold ArithmeticTypedSourceReadbackBudget.cost.
 lazy_match! goal with [|- height ?t = _] =>
  let (_,p) := measure t {contents:=[]} in exact $p end.
Qed.
End ArithmeticTypedSourceReadbackHeight.
Print Assumptions ArithmeticTypedSourceReadbackHeight.cost_exact.
