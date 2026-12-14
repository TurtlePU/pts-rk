(** A subterm whose original classifier is a literal sort needs only one
    substitution/readback pair and one real sweep history. Coordinate zero
    is the source clock, and coordinate twelve is the actual target context. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceLeafPackets ArithmeticTypedSourcePackets ArithmeticFusedCompactVariableOrigin ArithmeticFusedSymbolicRecursiveTyping
 ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicSite ArithmeticTypingRowDescent ArithmeticCallBounds ArithmeticCallSyntax ArithmeticNormalHistorySyntax
 ArithmeticNormalHistoryConstructors ArithmeticPairDeductions ArithmeticArgumentPruning ArithmeticGuardedPlateauDescent ArithmeticParallelPassObservation ArithmeticDiscreteOrder
 ArithmeticTypedVariable.
Module ArithmeticFusedSymbolicSortedSite.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation sub:=ArithmeticParallelPassObservation.sub.
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation srt:=(unary TSort). Local Abbreviation src:=ArithmeticFusedSymbolicRecursiveTyping.source.
Local Abbreviation receipt:=ArithmeticFusedSymbolicSite.receipt. Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf. Local Abbreviation store:=ArithmeticNormalHistorySyntax.storage.
Definition state Q Z p (s:nat->term):=And (Le (s 0)(low Q))(And (src Q (s 0)(Succ(s 1))(s 2)(s 5)(srt(s 6)))
 (And (receipt Q p (s 1)(s 3)(s 4)(s 5)(s 7)(s 8)(s 9)(s 10)(s 11))(And (win (normal_bound Q)(s 2)(s 12))(wf Z (s 1)(s 12))))).
Definition result Z (s:nat->term):=ty Z (s 1)(s 12)(s 9)(srt(s 6)).
Definition charges Q Z (p:nat->term):=[syntax_bound Q;normal_bound Q;low Q;store(p 0);normal_bound Z].
Definition bound Q Z p:=invoke Context (charges Q Z p).
Lemma state_ren Q Z p s f:rename_formula f (state Q Z p s)=state (rename_parameters f Q)(rename_parameters f Z)(ren f p)(ren f s).
Proof. unfold state,wf;cbn [rename_formula];rewrite ArithmeticFusedSymbolicRecursiveTyping.source_ren,ArithmeticFusedSymbolicSite.receipt_ren,
 ArithmeticFusedSymbolicTargetWindow.window_ren,ArithmeticNormalizedFacts.fact_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma state_sub Q Z p s f:subst_formula f (state Q Z p s)=state (subst_parameters f Q)(subst_parameters f Z)(sub f p)(sub f s).
Proof. unfold state,wf,ArithmeticNormalizedFacts.fact;cbn [subst_formula];rewrite ArithmeticFusedSymbolicSite.src_sub,ArithmeticFusedSymbolicSite.receipt_sub,
 ArithmeticFusedSymbolicTargetWindow.window_sub,ArithmeticCheckerFacts.fact_subst,ArithmeticTypedVariable.unary_subst;reflexivity. Qed.
Lemma result_ren Z s f:rename_formula f (result Z s)=result (rename_parameters f Z)(ren f s).
Proof. unfold result;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma result_sub Z s f:subst_formula f (result Z s)=result (subst_parameters f Z)(sub f s).
Proof. unfold result;rewrite ArithmeticTypedEnvironmentSyntax.typing_subst,ArithmeticTypedVariable.unary_subst;reflexivity. Qed.
Lemma state_bounded Q Z p s:bounded (state Q Z p s).
Proof. unfold state,src,receipt,wf,win,ArithmeticPairEnvelope.ArithmeticPairEnvelope.envelope,ArithmeticFusedCompactVariableOrigin.typed;
 repeat first [apply ArithmeticTypingRowDescent.result_bounded|apply ArithmeticNormalHistorySyntax.history_bounded|apply ArithmeticTypedEnvironmentSyntax.typing_bounded|
 apply ArithmeticHereditaryNormalSyntax.normal_bounded|apply fact_bounded|apply bounded_and|constructor]. Qed.
Lemma result_bounded Z s:bounded (result Z s). Proof. apply ArithmeticTypedEnvironmentSyntax.typing_bounded. Qed.
Lemma bound_ren Q Z p f:rn f (bound Q Z p)=bound (rename_parameters f Q)(rename_parameters f Z)(ren f p).
Proof. unfold bound,charges;rewrite ArithmeticCallSyntax.invoke_rename;cbn [map];rewrite ArithmeticNormalHistorySyntax.storage_rename;reflexivity. Qed.
Definition fit G Q Z p s (ss:derives G (state Q Z p s))(i:nat)(hi:i<13):derives G (Le (s i)(bound Q Z p)).
Proof.
 pose (r:=and_right _ _ _ ss). pose (ty0:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ r))).
 pose (receipt0:=and_left _ _ _ (and_right _ _ _ r)). pose (op:=and_left _ _ _ receipt0). pose (history:=and_right _ _ _ receipt0).
 pose (wf0:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ r))).
 pose (tybound:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [Succ(s 1);s 2;s 5;srt(s 6)] i ty0)).
 pose (rawbound:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute [s 3;s 4;s 5;s 7] i (and_left _ _ _ op))).
 pose (rdbound:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [s 1;s 7;s 8;s 9]i (and_right _ _ _ op))).
 pose (pay:=ArithmeticCallBounds.call_field G Context (charges Q Z p)). destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]];try lia.
 - eapply transitive;[exact (and_left _ _ _ ss)|exact (pay 2)].
 - eapply transitive;[exact (rdbound 0)|exact (pay 1)].
 - eapply transitive;[exact (tybound 1)|exact (pay 1)].
 - eapply transitive;[exact (rawbound 0)|exact (pay 0)].
 - eapply transitive;[exact (rawbound 1)|exact (pay 0)].
 - eapply transitive;[exact (tybound 2)|exact (pay 1)].
 - eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|eapply transitive;[exact (tybound 3)|exact (pay 1)]].
 - eapply transitive;[exact (rawbound 3)|exact (pay 0)].
 - eapply transitive;[exact (rdbound 2)|exact (pay 1)].
 - eapply transitive;[exact (rdbound 3)|exact (pay 1)].
 - eapply transitive;[eapply ArithmeticNormalHistoryConstructors.length_storage;eapply ArithmeticNormalHistorySyntax.length_bound;exact history|exact (pay 3)].
 - eapply transitive;[eapply ArithmeticNormalHistoryConstructors.table_storage;exact history|exact (pay 3)].
 - eapply transitive;[exact (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [s 1;s 12] 1 wf0))|exact (pay 4)].
Qed.
End ArithmeticFusedSymbolicSortedSite.
Print Assumptions ArithmeticFusedSymbolicSortedSite.fit.
