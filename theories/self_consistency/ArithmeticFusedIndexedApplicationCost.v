(** The standard reduction count stays fixed under an arbitrary insertion.
    Recover the shifted row in the very same standard table, so a second
    insertion can consume it without increasing the induction invariant. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticStandardBounds
 ArithmeticStandardOffsetSetup ArithmeticStandardOffsetSyntax ArithmeticStandardOffsetCarrier ArithmeticStandardOffset ArithmeticWeakOffsetSetup
 ArithmeticOffsetReadback ArithmeticOffsetNormalBridge ArithmeticFixedStandardRecovery ArithmeticStandardBoundSyntax ArithmeticStandardDataBudget
 ArithmeticStandardRecoveryCapacity ArithmeticCountedModelCarrier ArithmeticRelativeModelCarrier ArithmeticStandardProgressSetup ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetParameters ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticFormulaActions ArithmeticAdditionCancellation ArithmeticDigitBounds.
Module ArithmeticFusedIndexedApplicationCost.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module P:=ArithmeticStandardOffsetSetup.ArithmeticStandardOffsetSetup.
Module S0:=ArithmeticStandardOffsetSyntax.ArithmeticStandardOffsetSyntax.
Module C:=ArithmeticStandardOffsetCarrier.ArithmeticStandardOffsetCarrier.
Module B:=ArithmeticStandardDataBudget.ArithmeticStandardDataBudget.
Module R:=ArithmeticStandardRecoveryCapacity.ArithmeticStandardRecoveryCapacity.
Local Abbreviation std:=ArithmeticStandardProgram.fact.
Local Abbreviation nat0:=ArithmeticStandardProgressSetup.included_identity.
Local Abbreviation cost q:=(P.src_bound (Q.standards q)).
Definition fields p D T n a j b (i:nat):=match i with
 |0=>ArithmeticOffsetNormalBridge.original_bound p|1=>ArithmeticOffsetNormalBridge.original_table p|2=>P.out_aux_bound p|3=>P.out_aux p|4=>P.new_path_bound p|5=>P.new_path_table p
 |6=>P.new_standard_bound p|7=>P.new_standard_table p|8=>P.src_bound p|9=>P.src_original p|10=>P.src_aux p
 |11=>D|12=>P.src_bound p|13=>T|14=>n|15=>a|16=>j|_=>b end.
Definition edge_at G q D T n k d t j u a b (p:=Q.standards q)
 (mq:derives G (ArithmeticTypingOffsetSetup.conditions q))
 (hp:derives G (ArithmeticHeadPathProgram.model (cost q) (P.src_aux p) (Succ (cost q)) D))
 (hs:derives G (ArithmeticStandardProgram.model (cost q) D (Succ (cost q)) T))
 (hk:derives G (Le k n)) (hd:derives G (Le d (cost q))) (sc:derives G (S0.scope p n u))
 (old:derives G (S0.source p n t j u)) (left:derives G (S0.shifted p k d t a)) (right:derives G (S0.shifted p k d u b))
 (room:derives G (Le (R.limit (Add n d) a j) (cost q))):
 derives G (S0.source p (Add n d) a j b).
Proof.
 pose proof (ArithmeticTypingOffsetSetup.standard_conditions _ _ mq) as m.
 pose proof (ArithmeticTypingOffsetSetup.readback_preconditions _ _ mq) as pre.
 pose proof (C.weak_conditions _ _ m) as mw.
 pose proof (ArithmeticOffsetNormalBridge.source_scope _ _ _ _ _ _ _ _ _ m hk hd sc old left) as rawscope.
 pose proof (ArithmeticStandardOffset.transport _ _ _ _ _ _ _ _ _ _ m hk hd sc old left right) as row.
 assert (owned:derives G (std (cost q) T (Add n d) a j b)).
 { eapply and_right;eapply and_right;eapply (ArithmeticFixedStandardRecovery.construct G (fields p D T (Add n d) a j b)).
 apply and_intro;[exact (ArithmeticWeakOffsetSetup.target_original _ _ mw)|].
 apply and_intro;[exact (ArithmeticWeakOffsetSetup.target_auxiliary _ _ mw)|].
 apply and_intro;[exact (P.target_path _ _ m)|apply and_intro;[exact (P.target_standard _ _ m)|]].
 apply and_intro;[exact rawscope|apply and_intro;[exact row|]].
 apply and_intro;[exact (C.source_model _ _ m)|apply and_intro;[exact (C.source_auxiliary _ _ m)|]].
 apply and_intro;[exact hp|apply and_intro;[exact hs|apply and_intro]].
 - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact room].
 - eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact room]. }
 pose proof (ArithmeticStandardBounds.source_cover _ _ _ (and_left _ _ _ (and_right _ _ _ pre))) as pc.
 pose proof (ArithmeticStandardBounds.source_cover _ _ _ (and_right _ _ _ (and_right _ _ _ pre))) as tc.
 eapply (ArithmeticCountedModelCarrier.standard _ _ _ _ _ _ _ _ _ _ _ _ _ tc pc);[|exact hs|exact (P.source_standard _ _ m)|exact owned].
 eapply ArithmeticRelativeModelCarrier.included_models;[exact pc|apply reflexive|apply nat0|exact hp|exact (P.source_path _ _ m)].
Defined.
End ArithmeticFusedIndexedApplicationCost.
Print Assumptions ArithmeticFusedIndexedApplicationCost.edge_at.
