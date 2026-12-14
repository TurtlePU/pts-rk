From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticBoundedQuantifierBlocks ArithmeticScopeConstructors
 ArithmeticBinaryConstructors ArithmeticTreeCodes ArithmeticTermNodesBounds ArithmeticTermNodesViews ArithmeticTermNodesPositive
 ArithmeticBoundedTermNodes ArithmeticWorkerBodySortSupport ArithmeticWorkerBodySortShift ArithmeticWorkerBodySortViews ArithmeticSourceModelWitnesses
 ArithmeticClauseFormula ArithmeticExponentLaws.
From ManuscriptArithmeticPass Require Import PassRows.
From ManuscriptPassSize Require PassMass.
From ManuscriptFixedPass Require Export Measures.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Definition choose (tag:bool)(x y:term):=if tag then x else y.
Definition pair_field tag i (xs:list term):=choose tag(nth i xs Zero)(nth (S i) xs Zero).
Lemma choice_eq G tag s h x y (E:derives G(Eq s x))(F:derives G(Eq h y)):
 derives G(Eq(choose tag s h)(choose tag x y)).
Proof. destruct tag;assumption. Qed.
Lemma choose_ren tag x y f:rename_term f(choose tag x y)=choose tag(rename_term f x)(rename_term f y).
Proof. destruct tag;reflexivity. Qed.
Lemma initial_copy G p t u i (E:derives G(Eq t u))(R:derives G(initial p t i)):derives G(initial p u i).
Proof. apply and_intro;[eapply ArithmeticTermNodesBounds.transport|eapply ArithmeticWorkerBodySortShift.transport];
 [exact E|apply eq_reflexivity|part R|exact E|apply eq_reflexivity|part R]. Qed.
Lemma result_copy G p t u i (E:derives G(Eq t u))(R:derives G(result p t i)):derives G(result p u i).
Proof. apply and_intro;[eapply ArithmeticBoundedTermNodes.transport;[exact E|part R]|
 eapply ArithmeticWorkerBodySortShift.transport;[exact E|apply eq_reflexivity|part R]]. Qed.
Lemma result_mass G p t i j (E:derives G(Eq i j))(R:derives G(result p t i)):derives G(result p t j).
Proof. apply and_intro;[eapply ArithmeticBoundedTermNodes.enlarge;[apply ArithmeticExponentLaws.monotone;
  eapply right_equality;[exact E|apply reflexive]|part R]|part R]. Qed.
Lemma split_input G p q a b i Z (M:derives G(models p))
 (I:derives G(initial p(binary (ArithmeticBinaryConstructors.tag q)a b)i))
 (use:forall J f,ArithmeticSourceModelWitnesses.extends G J f ->forall l r,
 derives J(Eq(rename_term f i)(PassMass.parent l r))->
 derives J(initial(map_env f p)(rename_term f a)l)->derives J(initial(map_env f p)(rename_term f b)r)->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 pose (V:=ArithmeticTermNodesViews.node_view G q (p 4)(p 5) a b i ltac:(part M) (and_left _ _ _ I)).
 pose (S:=ArithmeticWorkerBodySortViews.children G q (p 6)(p 7)(p 8) a b ltac:(part M) (and_right _ _ _ I)).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact V].
 match goal with |-derives (?F::?ctx) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G (p 4) F);
 pose(H:=here ctx F);pose proof(m _ S)as sup;
 cbn [rename_formula] in sup;rewrite !ArithmeticWorkerBodySortSupport.fact_rename in sup end.
 eapply(use _ _ m (Var 1)(Var 0));[part H|apply and_intro;[part H|part sup]|apply and_intro;[part H|part sup]].
Qed.
