(** Recover scoped outputs for any literal pass row by replaying the scoped
    inputs in a common pass history. The scratch width disappears on return. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticEquality ArithmeticModelCarrier ArithmeticSourceModelWitnesses
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticTermTowerBounds.
From ManuscriptArithmeticPass Require Import DegreeProgram PassRows PassFunction PassExistenceStep RawViews Workspace PassFunding.
From ManuscriptFixedPass Require Allocation Resources.
From ManuscriptPassRounds Require RoundTransition RoundBudget.
From ManuscriptRoundPropagation Require Bank.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation env := (nat -> term).
Local Abbreviation left := ArithmeticAdditionCancellation.extend_right.
Local Abbreviation right := ArithmeticDigitBounds.extend_left.
Definition lift f (a:env) j:=rn f(a j).
(** Source width and history, pass width and history, raw service width and
    history, degree, depth, subject, marks, processed subject, marks, count. *)
Definition input (a:env):=And(old(a 0)(a 1))(And(sc(a 0)(a 1)(a 7)(a 8))
 (And(sc(a 0)(a 1)(a 7)(a 9))(And(table(a 2)(a 4)(a 5)(a 3))
 (And(old(a 4)(a 5))(pass(a 2)(a 3)(a 6)(a 8)(a 9)(a 10)(a 11)(a 12)))))).
Lemma input_ren a f:rename_formula f(input a)=input(lift f a).
Proof. unfold input,lift;cbn [rename_formula];rewrite !Allocation.old_ren,!sc_ren,table_ren,pass_ren;reflexivity. Qed.
Definition stage (a:env):=Add(Add(a 0)(a 6))(Add(a 2)(a 4)).
Lemma stage_ren a f:rn f(stage a)=stage(lift f a). Proof. reflexivity. Qed.
Lemma service_room G b:derives G(Le b(Resources.service b)).
Proof. eapply transitive;[apply Resources.room|].
 eapply transitive;[apply ArithmeticCallBounds.forget_successor,Workspace.successor_room_at|].
 eapply transitive;[apply (ArithmeticTermTowerBounds.increasing 256)|apply Workspace.priced].
Qed.
Definition scoped (a:env) V H W R x y c:=And(table V W R H)(And(old W R)
 (And(pass V H(a 6)(a 8)(a 9)x y c)(And(sc W R(a 7)x)(sc W R(a 7)y)))).
Definition estimates (F:term->term) z x y:=And(Le x(F z))(Le y(F z)).
Section Replay.
Variable F:term->term.
Hypothesis natural:forall z f,rn f(F z)=F(rn f z).
Hypothesis price:forall G a V H W R x y c,derives G(input a)->derives G(scoped a V H W R x y c)->
 derives G(estimates F(a 0)x y).
Local Ltac part h:=first [exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in part r].
Lemma staged G a T (I:derives G(input a))(raw:derives G(old(stage a)T)):
 derives G(estimates F(a 0)(a 10)(a 11)).
Proof.
 pose(b:=stage a). pose(M:=Add(Resources.service b)(RoundBudget.table_bound(Resources.store b))).
 assert(src:derives G(Allocation.input b T(a 6)(a 7)(a 8)(a 9))).
 { apply and_intro;[eapply transitive;[apply right|apply left]|].
   apply and_intro;[exact raw|apply and_intro];eapply ArithmeticModelCarrier.original_fact;
   [eapply transitive;[apply left|apply left]|part I|exact raw|part I
   |eapply transitive;[apply left|apply left]|part I|exact raw|part I]. }
 pose(tree:=RoundTransition.construct G M b T(a 7)(a 6)(a 8)(a 9)src(left _ _ _)(right _ _ _)).
 eapply(RoundTransition.read _ _ _ _ _ _ _ _ tree);intros J f mv p _ actual.
 pose(E:=lift f a). pose proof(mv _ I)as i;rewrite input_ren in i.
 change (derives J(RoundTransition.actual(stage E)(E 7)(E 6)(E 8)(E 9)(p 0)(p 1)(p 2)(p 3)(p 4))) in actual.
 pose(U:=Resources.store(stage E));pose(B:=Resources.service(stage E)).
 pose(installed:=and_left _ _ _ actual);pose(new:=and_left _ _ _ installed);pose(hist:=and_right _ _ _ installed).
 pose(rows:=and_right _ _ _ actual);pose(row:=and_left _ _ _ rows).
 assert(vb:derives J(Le(E 2)U)).
 { eapply transitive;[|apply Resources.pass_room];eapply transitive;[|apply service_room];eapply transitive;[apply left|apply right]. }
 assert(wb:derives J(Le(E 4)B)).
 { eapply transitive;[|apply service_room];eapply transitive;apply right. }
 pose(copy:=Bank.move_pass J (E 2)(E 3)(E 4)(E 5) U(p 1)B(p 0)(E 6)(E 8)(E 9)(E 10)(E 11)(E 12)
 vb wb ltac:(part i) new ltac:(part i) hist ltac:(part i)).
 pose(eq:=PassFunction.pass_unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ hist new row copy).
 assert(call:derives J(scoped E U(p 1)B(p 0)(p 2)(p 3)(p 4))).
 { apply and_intro;[exact hist|apply and_intro;[exact new|apply and_intro;[exact row|apply and_intro;part rows]]]. }
 pose(cost:=price _ E _ _ _ _ _ _ _ i call).
 unfold estimates;cbn [rename_formula];rewrite natural;apply and_intro;eapply left_equality;
 [exact(and_left _ _ _ eq)|exact(and_left _ _ _ cost)|exact(and_left _ _ _(and_right _ _ _ eq))|exact(and_right _ _ _ cost)].
Qed.
Theorem from_row G a (I:derives G(input a)):derives G(estimates F(a 0)(a 10)(a 11)).
Proof.
 eapply(PassFunding.open_original G(stage a));intros J f mv T raw _.
 pose proof(mv _ I)as i;rewrite input_ren in i;rewrite stage_ren in raw.
 unfold estimates;cbn [rename_formula];rewrite natural;exact(staged _ _ T i raw).
Qed.
End Replay.
