(** Install the selection at the literal action word and initialize the
    suffix at the exact argument and stamp copied by that substitution. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticCallBounds ArithmeticOccurrenceRoutes ArithmeticOccurrenceRouteBudget ArithmeticOccurrenceRouteLive ArithmeticOccurrenceRouteSteps ArithmeticOccurrenceRouteInduction ArithmeticOccurrenceRouteObservers ArithmeticOccurrenceWordSuffix ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceVariableAction ArithmeticFirstApplicationReturn ArithmeticVariableRouteSyntax ArithmeticVariableRouteBounds.
Module ArithmeticVariableRootEvent.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticVariableRouteSyntax.ArithmeticVariableRouteSyntax.
Local Abbreviation fs:=(nat->term).
Local Abbreviation var:=(unary TVar).
Local Abbreviation seed:=ArithmeticVariableRouteBounds.seed.
Local Abbreviation head:=ArithmeticOccurrenceRouteInduction.head.
Local Abbreviation box:=ArithmeticOccurrenceRouteSteps.copy_tables.
Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation num:=ArithmeticOccurrenceVariableAction.num.
Local Abbreviation width:=ArithmeticOccurrenceRouteBudget.width.
Local Abbreviation append:=ArithmeticOccurrenceRoutes.append.
Local Ltac get A:=first [exact A|exact (and_left _ _ _ A)|let x:=constr:(and_right _ _ _ A) in get x].
Theorem record G p d w n c k x e u a (M:derives G (seed p))(N:derives G (Le n(p 12)))(P:derives G (head p d w (Succ n)(var c)(p 16)))(I:derives G (num(box p)c k))(S:derives G (move(box p)k x e (var c)(p 16)u a))(T:derives G (Eq u x))(A:derives G (Eq a e)):derives G (output p (Succ d)(append(width(p 12))d w k x e) n u a).
Proof.
 pose (s:=fun i=>nth i [d;w;n;c;k;x;e] Zero).
 assert (C:derives G (move(box p)k x e (var c)(p 16)x e)) by (apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact S]|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact S]];repeat first [split|exact tt|apply eq_reflexivity|exact T|exact A]).
 pose proof (and_left _ _ _ M) as funds;pose proof (ArithmeticOccurrenceRouteObservers.room G p _ M) as room.
 assert (cap:forall i,derives G (Le (nth i [c;k] Zero)(p 12))) by (intro i;eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ Natural _ i I)|get funds]).
 assert (repl:derives G (Le x (p 12))) by (eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ Substitute _ 1 (and_left _ _ _ S))|get funds]).
 assert (stamp:derives G (Le e (p 12))) by (eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ Context _ 0 (and_right _ _ _ S))|get funds]).
 eapply (ArithmeticVariableRouteBounds.packet G p (Succ d)(append(width(p 12))d w k x e)n u a s Zero Zero).
 - intros [|[|[|[|[|[|[|i]]]]]]] h;try lia;first [apply reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ Tree _ 1 P)|apply reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ Tree _ 2 P)|eapply transitive;[first [exact N|exact (cap 0)|exact (cap 1)|exact repl|exact stamp]|exact room]].
 - apply and_intro;[exact P|apply and_intro;[exact I|exact C]].
 - apply ArithmeticOccurrenceWordSuffix.start.
 - apply zero.
 - eapply ArithmeticFirstApplicationReturn.current;[apply eq_reflexivity|apply symmetry;exact T|apply symmetry;exact A|eapply (ArithmeticOccurrenceRouteLive.start _ _ _ (p 13));[exact funds|apply and_intro;[exact N|apply and_intro;[exact repl|exact stamp]]]].
Qed.
End ArithmeticVariableRootEvent.
Print Assumptions ArithmeticVariableRootEvent.record.
