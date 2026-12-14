(** Read the original Tree at a specified slot of a literal Children row. *)
From ManuscriptSourceSix Require Export SignedFamily.
From PTSrk.SelfConsistency Require Import ArithmeticPairDeductions ArithmeticTypedSourceApplicationRules.
From ManuscriptArithmeticDecoration Require TagInductionChildren.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality.
Lemma field G i:forall (xs ys:list term), i<length xs->length xs=length ys->
 derives G(Eq(codes xs)(codes ys))->derives G(Eq(nth i xs Zero)(nth i ys Zero)).
Proof.
 induction i as [|i rec];intros [|x xs] [|y ys] ix size same;cbn[length]in *;try lia.
 - exact(ArithmeticPairDeductions.first _ _ _ _ _ same).
 - apply rec;[lia|lia|exact(ArithmeticPairDeductions.second _ _ _ _ _ same)].
Qed.
Lemma physical G W R cs js i (count:length cs=length js)(index:i<length js)
 (original:derives G(model W R(Succ W)))(kids:derives G(fact R(Succ W)Children[codes cs;codes js])):
 derives G(fact R(Succ W)Tree[nth i cs Zero;nth i js Zero]).
Proof.
 eapply(TagInductionChildren.open_list(length js));[reflexivity|exact original|exact kids|].
 intros J f mv ps size same trees;rewrite fact_rename;cbn[map].
 rewrite ArithmeticTypedSourceApplicationRules.codes_rename in same.
 pose proof(field J i ps (map(rename_term f)cs) ltac:(lia) ltac:(rewrite length_map;lia) same)as eq.
 rewrite TagInductionChildren.mapped_nth in eq.
 eapply two_equal;[exact eq|apply eq_reflexivity|exact(trees i index)].
Qed.
Print Assumptions physical.
