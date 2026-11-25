(** The published 729-level offset estimate also pays for variable raw and
    floor inputs. All four inputs are needed by the actual physical observer. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticProjectedBinderBudget ArithmeticProjectedBinderHeight
 ArithmeticTypingOffsetLimits ArithmeticTypingOffsetLimitActions.
Module ArithmeticFusedOuterRootPriceOffset.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Lemma flat t f (h:forall i,height (f i)=0):height (subst_term f t)=height t.
Proof. induction t;cbn [subst_term height];rewrite ?IHt,?IHt1,?IHt2;first [apply h|reflexivity]. Qed.
Definition shape:=ArithmeticTypingOffsetLimits.output_aux (Var 0) (Var 1) (Var 2) (Var 3).
Lemma cost:height shape=729.
Proof.
 pose (f:=fun i:nat=>match i with 0=>Var 0|1=>Var 1|_=>Zero end).
 assert (h:forall i,height (f i)=0) by (intros [|[|i]];reflexivity).
 rewrite <-(flat shape f h);unfold shape;rewrite ArithmeticTypingOffsetLimitActions.output_aux_subst.
 exact ArithmeticProjectedBinderHeight.cost_exact.
Qed.
Definition pay G C d W F B (bc:derives G (Le C B)) (bd:derives G (Le d B))
 (bw:derives G (Le W B)) (bf:derives G (Le F B)):
 derives G (And (Le (ArithmeticTypingOffsetLimits.output C d W F) (iterate 729 B))
                (Le (ArithmeticTypingOffsetLimits.output_aux C d W F) (iterate 729 B))).
Proof.
 pose (args:=fun i:nat=>match i with 0=>C|1=>d|2=>W|_=>F end).
 assert (inputs:forall i,derives G (Le (args i) B)) by (intros [|[|[|i]]];assumption).
 pose proof (expression_bound shape G args B inputs) as n;rewrite cost in n;unfold shape in n.
 rewrite ArithmeticTypingOffsetLimitActions.output_aux_subst in n;apply and_intro;[|exact n].
 eapply transitive;[apply ArithmeticTypingOffsetLimits.output_aux_cover_2|exact n].
Defined.
End ArithmeticFusedOuterRootPriceOffset.
Print Assumptions ArithmeticFusedOuterRootPriceOffset.pay.
