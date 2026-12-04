(** Every offset query at a tag node is paid by the source checker and the
    replay board's fixed raw width. No output key enters the width. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticTermTowerBounds
 ArithmeticScopeCarrier ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticExponentLaws.
From ManuscriptArithmeticDecoration Require RuleStorage Storage TagPackets.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFundedBoard Require Board.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Definition fields W Q:=Add Q(Add(Storage.ceiling W)(Storage.ceiling Q)).
Definition width W Q:=Workspace.price(fields W Q).
Definition scheduled W cap:=width W(Board.Q W cap).
Definition levels:=ArithmeticTermTowerBounds.height(scheduled(Var 0)(Var 1)).
Lemma fixed G W cap b (w:le G W b)(h:le G cap b):le G(scheduled W cap)(ArithmeticTermTowerBounds.iterate levels b).
Proof. exact(ArithmeticTermTowerBounds.expression_bound (scheduled(Var 0)(Var 1))G(fun i=>match i with 0=>W|_=>cap end)b
 ltac:(intros [|i];first[exact w|exact h])). Qed.
Lemma original G W Q:le G(Storage.ceiling W)(fields W Q).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]. Qed.
Lemma target G W Q:le G(Storage.ceiling Q)(fields W Q).
Proof. eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticDigitBounds.extend_left]. Qed.
Lemma numeric G W Q:le G Q(fields W Q).
Proof. apply ArithmeticAdditionCancellation.extend_right. Qed.
Lemma raw_room G W Q:le G Q(width W Q).
Proof. eapply transitive;[apply numeric|apply ArithmeticTermTowerBounds.increasing]. Qed.
Lemma address G W Q k d s t (cut:le G k Q)(amount:le G d Q)(old:le G s(fields W Q))(new:le G t(fields W Q)):
 le G(ArithmeticOffsetShiftProgram.query k d s t)(width W Q).
Proof.
 pose(a:=fun i=>nth i[k;d;s;t]Zero).
 exact(Workspace.pay G(ArithmeticOffsetShiftProgram.query(Var 0)(Var 1)(Var 2)(Var 3))a(fields W Q)
 ltac:(vm_compute;lia)ltac:(intros [|[|[|[|i]]]];first[exact(transitive _ _ _ _ cut(numeric _ _ _))|
 exact(transitive _ _ _ _ amount(numeric _ _ _))|exact old|exact new|destruct i;apply zero])).
Qed.
Print Assumptions fixed.
