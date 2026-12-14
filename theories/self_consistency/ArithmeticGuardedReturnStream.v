(** Append the counters, source occurrence and both actual substitution
    histories to bounded digit streams. The length pays every transition,
    including successive literal lambdas at an unchanged grade. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticDigitBounds ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticSuccessorDeductions
 ArithmeticMultiplicationOrder ArithmeticExponentLaws ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticBoundedDigits ArithmeticTableAppend ArithmeticCapturedLowerEntry
 ArithmeticGuardedMixedChain ArithmeticGuardedReturnCost ArithmeticNeutralClassifierReadback.
Module ArithmeticGuardedReturnStream.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation weight:=ArithmeticGuardedReturnCost.weight. Local Abbreviation link:=ArithmeticGuardedMixedChain.link.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF. Local Abbreviation append:=ArithmeticTableAppend.append.
Inductive column:=Count|Grade|SourceRow|BodyRaw|BodyTrace|ClassifierRaw|ClassifierTrace.
Definition width cap start:=Add cap start.
Definition room code w n:=Le (Succ code) (Exp (Mul w n)).
Definition progress cap start n k g j:=And (Le (Add k g) start) (Le (Add n (weight cap g j)) (weight cap start cap)).
Definition bound G cap start n k g j (p:derives G (progress cap start n k g j)):derives G (Le n (weight cap start cap)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact (and_right _ _ _ p)]. Defined.
Definition begin G cap start j (fit:derives G (Le j cap)):derives G (progress cap start Zero Zero start j).
Proof.
 apply and_intro;[eapply left_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|apply reflexive]|].
 eapply left_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|apply ArithmeticAdditionOrder.right_monotone;exact fit].
Defined.
Section Return.
Context (G:list formula) (cap start n before after k l g h:term) (e:link G k l g h).
Let Q:=ArithmeticGuardedMixedChain.target _ _ _ _ _ e.
Let next:=ArithmeticGuardedMixedChain.new _ _ _ _ _ e.
Let b:=ArithmeticGuardedMixedChain.body1 _ _ _ _ _ e.
Let x:=ArithmeticGuardedMixedChain.raw1 _ _ _ _ _ e. Let y:=ArithmeticGuardedMixedChain.raw_type1 _ _ _ _ _ e.
Let trace:=ArithmeticGuardedMixedChain.trace1 _ _ _ _ _ e. Let type_trace:=ArithmeticGuardedMixedChain.type_trace1 _ _ _ _ _ e.
Definition entry (c:column):=match c with Count=>l|Grade=>h|SourceRow=>after|BodyRaw=>x|BodyTrace=>trace|ClassifierRaw=>y|ClassifierTrace=>type_trace end.
Definition push codes col:=append (codes col) (width cap start) (Succ n) (entry col).
Context (p:derives G (progress cap start n k g before))
 (step:derives G (ArithmeticGuardedReturnCost.clock _ _ _ _ _ e cap before after)).
Definition advance:derives G (progress cap start (Succ n) l h after).
Proof.
 apply and_intro;[eapply transitive;[exact (ArithmeticGuardedMixedChain.budget _ _ _ _ _ e)|exact (and_left _ _ _ p)]|].
 eapply transitive;[|exact (and_right _ _ _ p)].
 eapply left_equality;[apply symmetry,ArithmeticSuccessorDeductions.left_successor|].
 eapply left_equality;[apply arithmetic,addition_successor|apply ArithmeticAdditionOrder.right_monotone;exact (ArithmeticGuardedReturnCost.transition _ _ _ _ _ e _ _ _ step)].
Defined.
Context (new_row:derives G (Le after cap)) (syntax_room:derives G (Le (syntax_bound Q) cap)) (normal_room:derives G (Le (normal_bound Q) cap)).
Local Abbreviation pair n0 a t z x0 h0:=(ArithmeticNeutralClassifierReadback.pair (syntax_bound Q)(syntax_table Q)(normal_bound Q)(normal_table Q) n0 a t z x0 h0).
Local Ltac field d:=first [exact d|exact (and_left _ _ _ d)|let r:=constr:(and_right _ _ _ d) in field r].
Definition history_bounds n0 a t z x0 h0 (rw:derives G (pair n0 a t z x0 h0)):derives G (And (Le x0 cap) (Le h0 cap)).
Proof.
 apply and_intro;eapply transitive;[|exact syntax_room| |exact normal_room];apply ArithmeticDiscreteOrder.reflects.
 - exact (field_bound _ _ _ Substitute [Zero;a;t;x0] 3 (and_left _ _ _ rw)).
 - exact (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n0;x0;h0;z] 2 (and_right _ _ _ rw)).
Defined.
Definition entry_fits c:derives G (Le (Succ (entry c)) (Exp (width cap start))).
Proof.
 pose (sum:=and_left _ _ _ advance).
 pose (actual:=ArithmeticGuardedMixedChain.second _ _ _ _ _ e).
 pose (tb:=history_bounds (next 0)(next 2) b (next 5) x trace ltac:(field actual)).
 pose (cb:=history_bounds (next 0)(next 2)(next 4)(next 6) y type_trace ltac:(field actual)).
 eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone|apply ArithmeticExponentLaws.lower].
 destruct c;cbn [entry].
 - eapply transitive;[|apply ArithmeticDigitBounds.extend_left];eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact sum].
 - eapply transitive;[|apply ArithmeticDigitBounds.extend_left];eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact sum].
 - exact (transitive _ _ _ _ new_row (ArithmeticAdditionCancellation.extend_right _ _ _)).
 - exact (transitive _ _ _ _ (and_left _ _ _ tb) (ArithmeticAdditionCancellation.extend_right _ _ _)).
 - exact (transitive _ _ _ _ (and_right _ _ _ tb) (ArithmeticAdditionCancellation.extend_right _ _ _)).
 - exact (transitive _ _ _ _ (and_left _ _ _ cb) (ArithmeticAdditionCancellation.extend_right _ _ _)).
 - exact (transitive _ _ _ _ (and_right _ _ _ cb) (ArithmeticAdditionCancellation.extend_right _ _ _)).
Defined.
Definition append_at (codes:column->term) (space:forall c,derives G (room (codes c) (width cap start) (Succ n))) c:
 derives G (And (room (push codes c) (width cap start) (Succ (Succ n)))
 (digit (push codes c) (width cap start) (Succ n) (entry c))).
Proof. apply and_intro;[apply ArithmeticTableAppend.append_range|apply ArithmeticTableAppend.append_digit];first [apply space|apply entry_fits]. Defined.
Definition preserve (codes:column->term) c i v (earlier:derives G (Le (Succ i) (Succ n)))
 (old:derives G (digit (codes c) (width cap start) i v)):derives G (digit (push codes c) (width cap start) i v).
Proof. apply ArithmeticTableAppend.old_digit;assumption. Defined.
End Return.
End ArithmeticGuardedReturnStream.
Print Assumptions ArithmeticGuardedReturnStream.advance.
Print Assumptions ArithmeticGuardedReturnStream.append_at.
