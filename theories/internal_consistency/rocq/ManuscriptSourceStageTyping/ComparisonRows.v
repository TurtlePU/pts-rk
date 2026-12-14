(** Read the bounded comparison at two actual original rows. Both tag
    witnesses are paid by their tagger rows. The enclosing tower supplies
    the same digit bound as in the original equality occurrence reader. *)
From Stdlib Require Import List Lia.
From ManuscriptSourceStageTyping Require Import ComparisonQuery.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptObservationCost Require Payment.
From PTSrk.SelfConsistency Require Import ArithmeticPairDeductions ArithmeticCallBounds ArithmeticDigitBounds
 ArithmeticAdditionCancellation ArithmeticBoundedDigits ArithmeticSourceModelWitnesses.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row Q R op xs:=(fact R(Succ Q)op xs).
Local Ltac component :=
 first[apply reflexive|lazymatch goal with |- derives ?G(Le ?v(pair_term ?l ?r))=>
 first[eapply(transitive G v l);[component|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound]|
 eapply(transitive G v r);[component|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]]end].
Definition registers p q d C s T U n x h y j z i:=nth i[p;q;d;C;s;T;U;n;x;h;y;j;z]Zero.
Lemma paid G e p q d C s T U n x h y j z
 (left:derives G(row (e 0)(e 1)Tree[p;tj d C s T]))(right:derives G(row (e 0)(e 1)Tree[q;tj d C s U]))
 (depth:derives G(row (e 0)(e 1)Natural[d;n]))
 (lhs:derives G(SubjectTags.row(Storage.ceiling(e 0))(e 2)p x h))
 (rhs:derives G(SubjectTags.row(Storage.ceiling(e 0))(e 2)q y j))
 (bound:derives G(Le z(e 7))):
 forall i,i<13->derives G(Le(registers p q d C s T U n x h y j z i)(limit e)).
Proof.
 pose(high:=ArithmeticDigitBounds.extend_left G(e 7)(Add(e 0)(Storage.ceiling(e 0)))).
 pose(big:=transitive _ _ _ _(ArithmeticDigitBounds.extend_left G(e 0)(Storage.ceiling(e 0)))high).
 pose(small:=transitive _ _ _ _(ArithmeticAdditionCancellation.extend_right G(e 0)(Storage.ceiling(e 0)))high).
 pose proof(transitive _ _ _ _(Payment.within _ _ _ _ _ 1 left)small)as one.
 pose proof(transitive _ _ _ _(Payment.within _ _ _ _ _ 1 right)small)as two.
 change(derives G(Le(tj d C s T)(limit e)))in one.
 change(derives G(Le(tj d C s U)(limit e)))in two.
 intros [|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]] ok;try lia;cbn[registers nth].
   all:first[exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 0 left)small)|
    exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 0 right)small)|
    exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 1 depth)small)|
    exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 1 lhs)big)|exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 2 lhs)big)|
    exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 1 rhs)big)|exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 2 rhs)big)|
    exact(transitive _ _ _ _ bound(ArithmeticAdditionCancellation.extend_right _ _ _))|
    solve[eapply transitive;[|exact one];unfold tj,unary;component]|
    solve[eapply transitive;[|exact two];unfold tj,unary;component]].
Qed.
Theorem at_pair G e p q d C s T U n x h y j z
 (all:derives G(ComparisonQuery.level e(Add p q)))
 (lp:derives G(Le p(e 3)))(lq:derives G(Le q(e 3)))
 (left:derives G(row (e 0)(e 1)Tree[p;tj d C s T]))(right:derives G(row (e 0)(e 1)Tree[q;tj d C s U]))
 (depth:derives G(row (e 0)(e 1)Natural[d;n]))
 (lhs:derives G(SubjectTags.row(Storage.ceiling(e 0))(e 2)p x h))
 (rhs:derives G(SubjectTags.row(Storage.ceiling(e 0))(e 2)q y j))
 (bound:derives G(Le z(e 7)))(digit:derives G(ArithmeticBoundedDigits.digitF(e 5)(e 6)(pos(e 4)(Add p q))z)):
 derives G(ComparisonQuery.output(sites e)z n T U x y).
Proof.
 eapply (ComparisonQuery.read _ _ _ (registers p q d C s T U n x h y j z) all).
 - exact(paid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ left right depth lhs rhs bound).
 - repeat first[exact lp|exact lq|exact left|exact right|exact depth|exact lhs|exact rhs|exact digit|apply eq_reflexivity|apply and_intro].
Qed.
Print Assumptions at_pair.
