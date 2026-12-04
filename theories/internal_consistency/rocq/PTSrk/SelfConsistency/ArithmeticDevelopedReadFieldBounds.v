(** A readback script obtained from a funded history leaves room to build
    original binder nodes in the same checker. In a range starting at a
    double exponential, each arithmetic constructor costs one tower row. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticSuccessorDeductions ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticExponentLaws
 ArithmeticAdditionOrder ArithmeticProductComparison ArithmeticTermTowerBounds
 ArithmeticConstructedStandardReadbackSyntax.
Module ArithmeticDevelopedReadFieldBounds.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticSuccessorDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Fixpoint depth t:=match t with
 | Zero | Var _=>0
 | Succ x | Exp x=>S(depth x)
 | Add x y | Mul x y=>S(Nat.max(depth x)(depth y))
 end.
Local Lemma double_sum G x:derives G(Le(Add(Exp x)(Exp x))(Exp(Exp x))).
Proof.
 eapply left_equality;[apply arithmetic,exponent_successor|].
 apply ArithmeticExponentLaws.monotone,ArithmeticExponentLaws.lower.
Qed.
Local Lemma double_product G x:derives G(Le(Mul(Exp(Exp x))(Exp(Exp x)))(Exp(Exp(Exp x)))).
Proof.
 eapply left_equality;[apply ArithmeticExponentLaws.sum|].
 apply ArithmeticExponentLaws.monotone,double_sum.
Qed.
Lemma commute h x:iterate h(Exp(Exp x))=Exp(Exp(iterate h x)).
Proof. induction h;cbn[iterate];congruence. Qed.
Theorem expression t G s x (fields:forall i,derives G(Le(s i)(Exp(Exp x)))):
 derives G(Le(subst_term s t)(iterate(depth t)(Exp(Exp x)))).
Proof.
 induction t;cbn[depth subst_term].
 - apply fields.
 - apply zero.
 - cbn[iterate];eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact IHt|apply ArithmeticExponentLaws.lower].
 - cbn[iterate];set (top:=iterate(Nat.max(depth t1)(depth t2))(Exp(Exp x)));eapply transitive with(t:=Add top top);[unfold top;apply ArithmeticAdditionOrder.monotone|unfold top;rewrite !commute;apply double_sum].
   + eapply transitive;[exact IHt1|apply height_monotone,Nat.le_max_l].
   + eapply transitive;[exact IHt2|apply height_monotone,Nat.le_max_r].
 - cbn[iterate];set (top:=iterate(Nat.max(depth t1)(depth t2))(Exp(Exp x)));eapply transitive with(t:=Mul top top);[unfold top;apply ArithmeticProductComparison.monotone|unfold top;rewrite !commute;apply double_product].
   + eapply transitive;[exact IHt1|apply height_monotone,Nat.le_max_l].
   + eapply transitive;[exact IHt2|apply height_monotone,Nat.le_max_r].
 - cbn[iterate];apply ArithmeticExponentLaws.monotone;exact IHt.
Qed.
Local Abbreviation cost:=ArithmeticConstructedStandardReadbackSyntax.normal_bound.
Lemma read_depth:depth(cost(Var 0))=77.
Proof. vm_compute;reflexivity. Qed.
Theorem read_fields G B v (bound:derives G(Le B(iterate 717 v))):
 derives G(Le(cost B)(iterate 794 v)).
Proof.
 pose(s:=fun _:nat=>B).
 assert(fields:forall i,derives G(Le(s i)(Exp(Exp(iterate 715 v)))))by(exact(fun _=>bound)).
 pose proof(expression (cost(Var 0)) G s(iterate 715 v)fields)as h.
 rewrite ArithmeticConstructedStandardReadbackSyntax.normal_bound_subst in h.
 change(derives G(Le(cost B)(iterate(depth(cost(Var 0)))(iterate 717 v))))in h.
 rewrite <-iterate_add in h;eapply transitive;[exact h|apply height_monotone;pose proof read_depth;lia].
Qed.
End ArithmeticDevelopedReadFieldBounds.
Print Assumptions ArithmeticDevelopedReadFieldBounds.read_fields.
