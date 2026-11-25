(** The seven streams have fixed tower overhead, even when many literal
    returns occupy their digit positions. The polynomial below bounds the
    exponent of the largest complete stream using its paid length. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticProductComparison ArithmeticMultiplicationOrder ArithmeticExponentLaws
 ArithmeticDigitBounds ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticCallSyntax ArithmeticTreeCodes
 ArithmeticGuardedReturnCost ArithmeticGuardedReturnStream ArithmeticGuardedCapturedStream ArithmeticCapturedIntermediate ArithmeticCapturedLowerEntry ArithmeticHereditaryNormalSetup.
Module ArithmeticGuardedStreamReserve.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticGuardedReturnStream.ArithmeticGuardedReturnStream.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Opaque ArithmeticTermTowerBounds.iterate.
Definition shelf w:=Exp (Mul w (Succ (Add (Mul (Succ w) w) w))).
Local Lemma shelf_11:ArithmeticTermTowerBounds.height (shelf (Var 0))=11. Proof. reflexivity. Qed.
Definition profile G cap start pos k g j T (p:derives G (progress cap start pos k g j))
 (r:derives G (room T (width cap start) (Succ pos))):derives G (Le T (shelf (width cap start))).
Proof.
 pose (a:=ArithmeticAdditionCancellation.extend_right G cap start). pose (b:=ArithmeticDigitBounds.extend_left G cap start).
 eapply transitive;[exact (ArithmeticCallBounds.forget_successor _ _ _ r)|].
 apply ArithmeticExponentLaws.monotone,ArithmeticMultiplicationOrder.right_monotone,ArithmeticSuccessorDeductions.successor_monotone.
 eapply transitive;[exact (bound _ _ _ _ _ _ _ p)|]. unfold ArithmeticGuardedReturnCost.weight,width.
 apply ArithmeticAdditionOrder.monotone;[apply ArithmeticProductComparison.monotone;[apply ArithmeticSuccessorDeductions.successor_monotone;exact a|exact b]|exact a].
Defined.
Definition separate G cap start pos k g j T (p:derives G (progress cap start pos k g j))
 (r:derives G (room T (width cap start) (Succ pos))):derives G (Le T (it 11 (width cap start))).
Proof.
 pose proof (ArithmeticTermTowerBounds.expression_bound (shelf (Var 0)) G (fun _=>width cap start) _ (fun _=>reflexive G _)) as h.
 rewrite shelf_11 in h;exact (transitive _ _ _ _ (profile _ _ _ _ _ _ _ _ p r) h).
Defined.
Definition all_columns:=[Count;Grade;SourceRow;BodyRaw;BodyTrace;ClassifierRaw;ClassifierTrace].
Definition packed (codes:column->term):=tuple_term (map codes all_columns).
Definition template:=tuple_term (map Var [0;1;2;3;4;5;6]).
Definition slot (i:nat):=nth i all_columns Count.
Local Lemma tuple_90:ArithmeticTermTowerBounds.height template=90. Proof. reflexivity. Qed.
Lemma instantiate codes:subst_term (fun i=>codes (slot i)) template=packed codes.
Proof. unfold template,packed;rewrite ArithmeticCallSyntax.tuple_subst;reflexivity. Qed.
Definition tuple_bound G codes w (fields:forall c,derives G (Le (codes c) w)):derives G (Le (packed codes) (it 90 w)).
Proof.
 pose proof (ArithmeticTermTowerBounds.expression_bound template G (fun i=>codes (slot i)) w (fun i=>fields (slot i))) as h.
 rewrite instantiate,tuple_90 in h;exact h.
Defined.
Definition common G v start (h:derives G (Le start (ArithmeticGuardedCapturedStream.cap v))):
 derives G (Le (width (Succ (ArithmeticGuardedCapturedStream.cap v)) start)(it 3672 v)).
Proof.
 change (it 3672 v) with (it (2+3670) v);rewrite ArithmeticTermTowerBounds.iterate_add.
 apply ArithmeticTermTowerBounds.sum_bound.
 - change (it 3670 v) with (Exp (it 3669 v));apply ArithmeticExponentLaws.lower.
 - eapply transitive;[exact h|]. change (it 3670 v) with (Exp (it 3669 v)).
   apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower.
Defined.
Definition old_grade G P Q Z v s b x h y d (place:ArithmeticCapturedIntermediate.room G P Q Z v)
 (old:derives G (ArithmeticCapturedLowerEntry.row P s b x h y d)):derives G (Le (s 10) (ArithmeticGuardedCapturedStream.cap v)).
Proof.
 assert (nat0:derives G (fact (syntax_table P)(Succ(syntax_bound P)) Natural [s 9;s 10])).
 { let rec field h:=first [exact h|exact (and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h) in field a] in field old. }
 eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ Natural [s 9;s 10] 1 nat0)|].
 eapply transitive;[|exact (ArithmeticCapturedIntermediate.syntax_bound_paid _ _ _ _ _ place)].
 exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (ArithmeticCapturedIntermediate.from_children _ _ _ _ _ place)))).
Defined.
Definition packed_paid G v start pos k g j codes (h:derives G (Le start (ArithmeticGuardedCapturedStream.cap v)))
 (p:derives G (progress (Succ (ArithmeticGuardedCapturedStream.cap v)) start pos k g j))
 (space:forall c,derives G (room (codes c) (width (Succ (ArithmeticGuardedCapturedStream.cap v)) start) (Succ pos))):
 derives G (Le (packed codes) (it 3773 v)).
Proof.
 change (it 3773 v) with (it (90+(11+3672)) v);rewrite ArithmeticTermTowerBounds.iterate_add,(ArithmeticTermTowerBounds.iterate_add 11 3672).
 apply tuple_bound;intro c;eapply transitive;[exact (separate _ _ _ _ _ _ _ _ p (space c))|
 apply ArithmeticTermTowerBounds.monotone;exact (common _ _ _ h)].
Defined.
End ArithmeticGuardedStreamReserve.
Print Assumptions ArithmeticGuardedStreamReserve.old_grade.
Print Assumptions ArithmeticGuardedStreamReserve.packed_paid.
