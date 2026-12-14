(** Internal elementary-expression bounds. The fixed tower height is computed
    from syntax; all numerical inequalities are deductions in the original EA. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticProductComparison ArithmeticExponentLaws ArithmeticCallBounds.
Module ArithmeticTermTowerBounds.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallBounds.ArithmeticCallBounds.
Fixpoint iterate k t:=match k with 0=>t|S k=>Exp (iterate k t) end.
Fixpoint height t:=match t with
|Var _|Zero=>0|Succ t|Exp t=>S (height t)
|Add s t=>S (S (Nat.max (height s) (height t)))
|Mul s t=>S (S (S (Nat.max (height s) (height t)))) end.
Lemma iterate_rename k t f : rename_term f (iterate k t)=iterate k (rename_term f t).
Proof. induction k;cbn [iterate rename_term];rewrite ?IHk;reflexivity. Qed.
Lemma iterate_subst k t s : subst_term s (iterate k t)=iterate k (subst_term s t).
Proof. induction k;cbn [iterate subst_term];rewrite ?IHk;reflexivity. Qed.
Lemma iterate_add k j t : iterate (k+j) t=iterate k (iterate j t).
Proof. induction k;cbn [Nat.add iterate];rewrite ?IHk;reflexivity. Qed.
Definition increasing k : forall G t,derives G (Le t (iterate k t)).
Proof. induction k;intros;[apply reflexive|eapply transitive;[apply IHk|apply forget_successor,ArithmeticExponentLaws.lower]]. Defined.
Definition monotone k : forall G s t,derives G (Le s t)->derives G (Le (iterate k s) (iterate k t)).
Proof. induction k;intros G s t H;[exact H|apply ArithmeticExponentLaws.monotone,IHk,H]. Defined.
Definition height_monotone k j (H:k<=j) G t : derives G (Le (iterate k t) (iterate j t)).
Proof.
  revert k H;induction j;intros [|k] H.
  - apply reflexive.
  - exfalso;lia.
  - apply increasing.
  - apply ArithmeticExponentLaws.monotone,IHj;lia.
Defined.
Definition sum_bound G s t B (HS:derives G (Le s B)) (HT:derives G (Le t B)) :
  derives G (Le (Add s t) (iterate 2 B)).
Proof.
  eapply transitive;[apply ArithmeticAdditionOrder.monotone;[exact HS|exact HT]|].
  eapply transitive with (t:=Exp (Succ B)).
  - eapply right_equality;[apply symmetry;apply arithmetic,exponent_successor|].
    apply ArithmeticAdditionOrder.monotone;apply forget_successor,ArithmeticExponentLaws.lower.
  - apply ArithmeticExponentLaws.monotone,ArithmeticExponentLaws.lower.
Defined.
Definition product_bound G s t B (HS:derives G (Le s B)) (HT:derives G (Le t B)) :
  derives G (Le (Mul s t) (iterate 3 B)).
Proof.
  eapply transitive with (t:=Mul (Exp B) (Exp B)).
  - apply ArithmeticProductComparison.monotone.
    + eapply transitive;[exact HS|apply forget_successor,ArithmeticExponentLaws.lower].
    + eapply transitive;[exact HT|apply forget_successor,ArithmeticExponentLaws.lower].
  - eapply left_equality;[apply ArithmeticExponentLaws.sum|].
    apply ArithmeticExponentLaws.monotone;apply sum_bound;apply reflexive.
Defined.
Definition expression_bound t : forall G s B,(forall i,derives G (Le (s i) B))->
  derives G (Le (subst_term s t) (iterate (height t) B)).
Proof.
  induction t;intros G s B HB;cbn [subst_term height iterate].
  - apply HB.
  - apply zero.
  - eapply transitive;[apply successor_monotone,IHt,HB|apply ArithmeticExponentLaws.lower].
  - apply sum_bound;
      [eapply transitive;[apply IHt1,HB|apply height_monotone,Nat.le_max_l]|
       eapply transitive;[apply IHt2,HB|apply height_monotone,Nat.le_max_r]].
  - apply product_bound;
      [eapply transitive;[apply IHt1,HB|apply height_monotone,Nat.le_max_l]|
       eapply transitive;[apply IHt2,HB|apply height_monotone,Nat.le_max_r]].
  - apply ArithmeticExponentLaws.monotone,IHt,HB.
Defined.
End ArithmeticTermTowerBounds.
Print Assumptions ArithmeticTermTowerBounds.expression_bound.
