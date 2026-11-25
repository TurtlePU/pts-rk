(** Every field needed by the next retained call has a uniform numerical
    bound. This price depends only on the three finite models at the root
    and works unchanged at each predecessor. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticFusedSymbolicSite ArithmeticCallBounds
 ArithmeticFusedSymbolicRecursiveTyping ArithmeticCapturedBinderRows ArithmeticNormalHistorySyntax ArithmeticNormalHistoryConstructors ArithmeticFusedCompactVariableOrigin
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticTypingRowDescent ArithmeticPairDeductions ArithmeticArgumentPruning ArithmeticCallSyntax
 ArithmeticParallelPassObservation.
Module ArithmeticFusedSymbolicSiteBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation store:=ArithmeticNormalHistorySyntax.storage. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation state:=ArithmeticFusedSymbolicSite.state. Local Abbreviation src:=ArithmeticFusedSymbolicRecursiveTyping.source.
Local Abbreviation receipt:=ArithmeticFusedSymbolicSite.receipt. Local Abbreviation srt:=(unary TSort).
Definition charges Q (p q:nat->term):=[syntax_bound Q;normal_bound Q;low Q;store(p 0);store(q 0)].
Definition limit Q p q:=invoke Context (charges Q p q).
Lemma limit_ren Q p q f:rename_term f (limit Q p q)=limit (rename_parameters f Q)(ArithmeticParallelPassObservation.ren f p)(ArithmeticParallelPassObservation.ren f q).
Proof. unfold limit,charges;rewrite ArithmeticCallSyntax.invoke_rename;cbn [map];rewrite !ArithmeticNormalHistorySyntax.storage_rename;reflexivity. Qed.
Definition field G Q p q (s:nat->term) (site:derives G (state Q p q s)) (i:nat) (valid:i<17):derives G (Le (s i)(limit Q p q)).
Proof.
 pose (st:=and_right _ _ _ site). pose (st1:=and_right _ _ _ st). pose (op:=and_right _ _ _ st1).
 pose (left:=and_left _ _ _ op). pose (right:=and_right _ _ _ op).
 pose (a:=and_left _ _ _ left). pose (b:=and_left _ _ _ right). pose (ah:=and_right _ _ _ left). pose (bh:=and_right _ _ _ right).
 pose (raw0:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute [s 2;s 3;s 4;s 6] i (and_left _ _ _ a))).
 pose (read0:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [s 0;s 6;s 7;s 8] i (and_right _ _ _ a))).
 pose (read1:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [s 0;s 9;s 10;s 11] i (and_right _ _ _ b))).
 pose (typed:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ st1))).
 pose (type0:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing)
 [Succ(s 0);s 1;s 5;srt(s 16)] i typed)).
 pose (pay:=ArithmeticCallBounds.call_field G Context (charges Q p q)).
 destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]]]];try lia.
 - eapply transitive;[exact (read0 0)|exact (pay 1)].
 - eapply transitive;[exact (type0 1)|exact (pay 1)].
 - eapply transitive;[exact (raw0 0)|exact (pay 0)].
 - eapply transitive;[exact (raw0 1)|exact (pay 0)].
 - eapply transitive;[exact (raw0 2)|exact (pay 0)].
 - eapply transitive;[exact (type0 2)|exact (pay 1)].
 - eapply transitive;[exact (raw0 3)|exact (pay 0)].
 - eapply transitive;[exact (read0 2)|exact (pay 1)].
 - eapply transitive;[exact (read0 3)|exact (pay 1)].
 - eapply transitive;[exact (read1 1)|exact (pay 1)].
 - eapply transitive;[exact (read1 2)|exact (pay 1)].
 - eapply transitive;[exact (read1 3)|exact (pay 1)].
 - eapply transitive;[eapply ArithmeticNormalHistoryConstructors.length_storage;eapply ArithmeticNormalHistorySyntax.length_bound;exact ah|exact (pay 3)].
 - eapply transitive;[eapply ArithmeticNormalHistoryConstructors.table_storage;exact ah|exact (pay 3)].
 - eapply transitive;[eapply ArithmeticNormalHistoryConstructors.table_storage;exact bh|exact (pay 4)].
 - eapply transitive;[exact (and_left _ _ _ site)|exact (pay 2)].
 - eapply transitive;[apply ArithmeticCallBounds.forget_successor;apply ArithmeticPairDeductions.right_bound|].
   eapply transitive;[exact (type0 3)|exact (pay 1)].
Qed.
End ArithmeticFusedSymbolicSiteBounds.
Print Assumptions ArithmeticFusedSymbolicSiteBounds.field.
