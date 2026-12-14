From Stdlib Require Import List Lia.
From SourceInduction Require PacketSchedule.
From ManuscriptChangedDomain Require Plan Guards.
From ManuscriptEqualityFamily Require Walk.
From ManuscriptMeasuredCongruence Require Board.
From ManuscriptMeasuredRules Require Classifier.
From ManuscriptFormationEquality Require Joint.
From ManuscriptFormationOperator Require Side.
From ManuscriptFormationGraph Require CutCollect CutEmit CutState.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation U:=(unary TSort).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation ans G e j h:=(derives G(CutState.answer e j h)).
Definition judgment (product:bool) (v:env):=
 if product then ej(v 0)(v 1)(pi(v 4)(v 6))(pi(v 5)(v 7))(U(v 14))
 else ej(v 0)(v 1)(lam(v 4)(v 8))(lam(v 5)(v 9))(pi(v 4)(v 6)).
Section Write.
Context {G e z out v C c} {h:term}
 (board:Board.world G e z out)(sc:Workspace.small G v C)(space:le G(Workspace.price C)(e 7))
 (gd:Guards.ready G(e 5)(e 6)v)(clock:le G c(e 8)).
Lemma write s t (paid:le G(Succ t)c)(children:CutCollect.occur G e t(ManuscriptChangedDomain.Plan.kids s v)):
 ans G e(ManuscriptChangedDomain.Plan.label s v)(Succ t).
Proof.
 apply(CutEmit.replay _ _ _ _ _ _ (Board.tables board)(fun i=>transitive _ _ _ _(ManuscriptChangedDomain.Plan.fits _ _ _ s sc i)space)
 (reflexive _ _)(transitive _ _ _ _ paid clock)(gd s));[destruct s;apply eq_reflexivity|exact children].
Qed.
Definition save j t (paid:le G t c)(row:ans G e j t):derives G(Side.saved out j c):=
 Board.save G e z out j c board(Walk.widen G e j t c(Board.tables board)row paid clock).
Local Ltac children tac:=repeat first[apply Walk.nil_rows|apply Walk.cons_rows;[solve[tac]|]].
Theorem product
 (paid:le G(Succ h)c)(ctx:ans G e(cj(v 0)(v 1))h)
 (A:ans G e(tj(v 0)(v 1)(v 4)(U(v 10)))h)(A':ans G e(tj(v 0)(v 1)(v 5)(U(v 10)))h)
 (B:ans G e(tj(v 3)(ext(v 1)(v 4))(v 6)(U(v 11)))h)
 (B':ans G e(tj(v 3)(ext(v 1)(v 5))(v 7)(U(v 11)))h):
 derives G(PacketSchedule.packet Classifier.joint out c(judgment true v)).
Proof.
 pose(left:=write ManuscriptChangedDomain.Plan.left_pi h paid ltac:(children ltac:(first[exact A|exact B]))).
 pose(right:=write ManuscriptChangedDomain.Plan.right_pi h paid ltac:(children ltac:(first[exact A'|exact B']))).
 pose(sort:=write ManuscriptChangedDomain.Plan.base_sort h paid ltac:(children ltac:(first[exact ctx]))).
 apply(Classifier.put _ _ _ _ _ _ _ _ (Joint.equality _ _ _ _ _ _ _ _ (save _ _ paid left)(save _ _ paid right))).
 exact(Side.classify _ _ _ _ _ _ _ _ _ (reflexive _ _)(reflexive _ _)(save _ _ paid sort)).
Qed.
Theorem lambda
 (paid:le G(Walk.height 4 h)c)(left:derives G(Side.saved out(tj(v 0)(v 1)(lam(v 4)(v 8))(pi(v 4)(v 6)))c))
 (domain:ans G e(ej(v 0)(v 1)(v 4)(v 5)(U(v 10)))h)
 (A:ans G e(tj(v 0)(v 1)(v 4)(U(v 10)))h)(A':ans G e(tj(v 0)(v 1)(v 5)(U(v 10)))h)
 (B:ans G e(tj(v 3)(ext(v 1)(v 4))(v 6)(U(v 11)))h)
 (B':ans G e(tj(v 3)(ext(v 1)(v 5))(v 6)(U(v 11)))h)
 (t':ans G e(tj(v 3)(ext(v 1)(v 5))(v 9)(v 6))h):
 derives G(PacketSchedule.packet Classifier.joint out c(judgment false v)).
Proof.
 assert(room:forall i,i<=4->le G(Walk.height i h)c)
  by(intros;eapply transitive;[apply Walk.levels;eassumption|exact paid]).
 pose(formed:=write ManuscriptChangedDomain.Plan.left_pi h(room 1 ltac:(lia)) ltac:(children ltac:(first[exact A|exact B]))).
 pose(principal:=write ManuscriptChangedDomain.Plan.right_lambda h(room 1 ltac:(lia)) ltac:(children ltac:(first[exact A'|exact B'|exact t']))).
 pose(idB:=write ManuscriptChangedDomain.Plan.body_refl h(room 1 ltac:(lia)) ltac:(children ltac:(first[exact B]))).
 pose(dom:=Walk.widen _ _ _ _ _ (Board.tables board)domain(Walk.levels G 0 1 h ltac:(lia))
    (transitive _ _ _ _ (room 1 ltac:(lia))clock)).
 pose(forward:=write ManuscriptChangedDomain.Plan.product_path (Succ h)(room 2 ltac:(lia)) ltac:(children ltac:(first[exact dom|exact idB]))).
 pose(back:=write ManuscriptChangedDomain.Plan.reverse_path (Walk.height 2 h)(room 3 ltac:(lia)) ltac:(children ltac:(exact forward))).
 pose(big:=Walk.widen _ _ _ _ _ (Board.tables board)principal(Walk.levels G 1 3 h ltac:(lia))
    (transitive _ _ _ _ (room 3 ltac:(lia))clock)).
 pose(right:=write ManuscriptChangedDomain.Plan.cast_right (Walk.height 3 h)paid ltac:(children ltac:(first[exact big|exact back]))).
 apply(Classifier.put _ _ _ _ _ _ _ _ (Joint.equality _ _ _ _ _ _ _ _ left(save _ _ paid right))).
 exact(Side.classify _ _ _ _ _ _ _ _ _ (reflexive _ _)(reflexive _ _)(save _ _ (room 1 ltac:(lia)) formed)).
Qed.
End Write.
Print Assumptions product.
Print Assumptions lambda.
