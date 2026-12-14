(** Remaining space in a 2048-position pass slot after physical execution.
    These widths fund one original service, one pass receiver and distinct
    six-rule and paired-label receivers for the propagation step. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticTermTowerBounds ArithmeticTowerFixedIteration ArithmeticSourceWindowBudget ArithmeticOrderDeductions ArithmeticNumeralExponent
 ArithmeticAdditionAssociativity ArithmeticTreeCodes ArithmeticFiniteSetActions ArithmeticProductComparison ArithmeticSuccessorDeductions ArithmeticExponentLaws.
From ManuscriptArithmeticPass Require TowerFunding Workspace.
From ManuscriptFixedPass Require Resources.
From ManuscriptPassRounds Require Import RoundLogic RoundSlot.
From ManuscriptPassRounds Require RoundBudget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition raw v:=it 1280 v.
Definition six v:=it 1536 v.
Definition marks v:=it 1792 v.
Definition widths v:=fields[six v;marks v;marks v;raw v](fun _=>Zero).
Definition records v R a:=fields[raw v;R;six v;a 0;marks v;a 1;marks v;a 2](fun _=>Zero).
Definition table_bill V:=ArithmeticFiniteSetActions.capacity(Succ V).
Lemma raw_fund G w v (W:derives G(Le w v)):derives G(Le(Resources.store w)(raw v)).
Proof. eapply transitive;[exact(RoundBudget.history _ _ _ W)|apply ArithmeticTermTowerBounds.height_monotone].
 unfold RoundBudget.history_levels,RoundBudget.service_levels,TowerFunding.stride;pose proof RoundBudget.receiver_fits;lia. Qed.
Lemma raw_to_six v:Workspace.price(raw v)=six v.
Proof. unfold Workspace.price,raw,six;exact(eq_sym(ArithmeticTermTowerBounds.iterate_add 256 1280 v)). Qed.
Lemma six_to_marks v:Workspace.price(six v)=marks v.
Proof. unfold Workspace.price,marks,six;exact(eq_sym(ArithmeticTermTowerBounds.iterate_add 256 1536 v)). Qed.
Lemma distance G e i:derives G(Le(ArithmeticTowerFixedIteration.advance 2048(index e i))(index e(Succ i))).
Proof. eapply left_equality;[apply symmetry,ArithmeticTowerFixedIteration.advance_add|].
 eapply left_equality with(s:=Add(index e i)RoundSlot.rate);[apply addition_right;exact(ArithmeticNumeralExponent.power 11 G)|].
 eapply left_equality;[apply symmetry,ArithmeticAdditionAssociativity.associative|].
 eapply right_equality;[apply addition_right,symmetry,arithmetic,multiplication_successor|apply reflexive].
Qed.
Lemma complete G e i v next (S:derives G(valid e))(last:derives G(Le(index e(e 0))(e 9)))
 (I:derives G(Le(Succ i)(e 0)))(P:derives G(selected e i v))(N:derives G(selected e(Succ i)next)):
 derives G(Le(it 2048 v)next).
Proof. eapply ArithmeticSourceWindowBudget.repeated;[exact S|apply distance|eapply transitive;[apply index_mono,I|exact last]|exact P|exact N]. Qed.
Lemma size G v y (Y:derives G(Le y(marks v))):derives G(Le(table_bill y)(it 2048 v)).
Proof.
 pose proof(ArithmeticTermTowerBounds.expression_bound (table_bill(Var 0)) G(fun _=>y)(marks v)(fun _=>Y))as H.
 eapply transitive;[exact H|]. unfold marks;rewrite <-ArithmeticTermTowerBounds.iterate_add.
 apply ArithmeticTermTowerBounds.height_monotone.
 assert(tiny:ArithmeticTermTowerBounds.height(table_bill(Var 0))<=16)by(vm_compute;lia);lia.
Qed.
Lemma bounded_width G v i:derives G(Le(widths v i)(marks v)).
Proof. intros;destruct i as [|[|[|[|i]]]];first[apply reflexive|apply ArithmeticTermTowerBounds.height_monotone;lia|apply zero]. Qed.
Print Assumptions complete.
Print Assumptions size.
