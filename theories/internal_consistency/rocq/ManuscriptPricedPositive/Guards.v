(** Physical layout following the 53 firing registers. Offsets 0..7
    describe the actual operator conversion and its abstraction child.
    Offset 8 is the body tag's tail. Only the signed branch uses 9..11. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticBinaryConstructors.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require GradeDispatch.
From ManuscriptPassCertificateCost Require Double Composition.
From ManuscriptPositiveRouting Require Principal.
From ManuscriptPricedDeletion Require Leaves.
From ManuscriptHitCommon Require Edge.
From ManuscriptPricedReturn Require AtApplication Judgment.
From ManuscriptPricedSubjectSite Require Subject Fees.
From ManuscriptPricedSubject Require Result.
From ManuscriptPricedFireOne Require Leaf Strong.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Definition layout (a t d:env):=Leaf.literal a t(d 0)(d 1)(d 2)(d 3)(d 4)(d 5)(d 6)(d 7).
Definition leaves k tail:=Or(Leaf.leaf k Leaves.sort_leaf tail)
 (Or(Leaf.leaf k Leaves.variable_leaf tail)(Leaf.leaf k Leaves.product_leaf tail)).
Lemma select G k tail Z (test:derives G(leaves k tail))
 (use:forall J,GradeDispatch.widen G J->forall kind,derives J(Leaf.leaf k kind tail)->derives J Z):
 derives G Z.
Proof.
 eapply(GradeDispatch.either _ _ _ _ test);intros J lift tag.
 - exact(use J lift Leaves.sort_leaf tag).
 - eapply(GradeDispatch.either _ _ _ _ tag);intros I next node;
   first[exact(use I(fun A x=>next A(lift A x))Leaves.variable_leaf node)|
   exact(use I(fun A x=>next A(lift A x))Leaves.product_leaf node)].
Qed.
Definition operator_input (e a t d:env):=And(Strong.operator_edge e a t(d 9)(d 10)(d 11))
 (Composition.ticket(e 20)(a 9)(d 11)).
Definition conclusion (signed:bool)(e a t d:env):=if signed then
 Imp(operator_input e a t d)(Strong.result e a t(d 9)) else AtApplication.result e a(t 6)(t 7).
Lemma conclusion_small signed e a t d:bounded(conclusion signed e a t d).
Proof.
 destruct signed;[|apply Judgment.small].
 apply bounded_imp.
 - apply bounded_and;[apply bounded_and;[apply fact_bounded|apply bounded_and;apply fact_bounded]|apply bounded_le].
 - apply bounded_and;[apply Judgment.small|].
   apply bounded_and;[apply fact_bounded|].
   apply bounded_ex,bounded_and;[apply fact_bounded|apply bounded_ex,fact_bounded].
Qed.
Lemma layout_ren a t d f:rename_formula f(layout a t d)=layout(act f a)(act f t)(act f d).
Proof. apply Leaf.literal_ren. Qed.
Lemma leaves_ren k tail f:rename_formula f(leaves k tail)=leaves(rn f k)(rn f tail).
Proof. unfold leaves;cbn [rename_formula];rewrite !Leaf.leaf_ren;reflexivity. Qed.
Lemma operator_ren e a t d f:rename_formula f(operator_input e a t d)=operator_input(act f e)(act f a)(act f t)(act f d).
Proof. unfold operator_input,Strong.operator_edge,Edge.rows,Edge.code,Edge.tree;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma signed_ren e a t l f:rename_formula f(Strong.result e a t l)=Strong.result(act f e)(act f a)(act f t)(rn f l).
Proof.
 change(And(rename_formula f(AtApplication.result e a(t 6)(t 7)))
 (rename_formula f(Subject.result e a l(t 13)(t 6)))=Strong.result(act f e)(act f a)(act f t)(rn f l)).
 unfold Strong.result;rewrite AtApplication.result_ren.
 unfold ManuscriptPricedSubjectSite.Subject.result;rewrite ManuscriptPricedSubject.Result.result_ren;unfold TypingProgram.ap;rewrite !ArithmeticBinaryConstructors.binary_rename.
 unfold Fees.budget,Double.ceiling,Composition.weight;cbn [rn];rewrite Principal.cert_ren;reflexivity.
Qed.
Lemma conclusion_ren signed e a t d f:rename_formula f(conclusion signed e a t d)=conclusion signed(act f e)(act f a)(act f t)(act f d).
Proof. destruct signed;[|apply AtApplication.result_ren].
 change(Imp(rename_formula f(operator_input e a t d))(rename_formula f(Strong.result e a t(d 9)))=conclusion true(act f e)(act f a)(act f t)(act f d)).
 rewrite operator_ren,signed_ren;reflexivity. Qed.
Print Assumptions select.
Print Assumptions conclusion_small.
