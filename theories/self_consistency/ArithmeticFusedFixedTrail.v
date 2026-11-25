(** A stored fixed-origin replacement can have any normal head. All insertions
    above its protected declaration context combine on this particular pair.
    Recover the combined lookup map in the small observer for the next edge. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticAdditionAssociativity ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticOffsetContextInvariant ArithmeticOffsetLookupSyntax ArithmeticOffsetSubstitutionSetup
 ArithmeticFixedOriginSyntax ArithmeticTypedOffsetPrefix ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels ArithmeticTypingOffsetReamount ArithmeticFusedFutureGuardedWorld
 ArithmeticFusedFutureGuardedEntries ArithmeticFusedFutureInsertionFixed ArithmeticFusedFutureInsertionBinder
 ArithmeticFusedFutureMixedPrefix ArithmeticFusedLookupRecovery ArithmeticFusedScopedPaths.
Module ArithmeticFusedFixedTrail.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module H:=ArithmeticFusedScopedPaths.ArithmeticFusedScopedPaths.
Module F:=ArithmeticFusedFutureGuardedEntries.ArithmeticFusedFutureGuardedEntries.
Module M:=ArithmeticFusedFutureMixedPrefix.ArithmeticFusedFutureMixedPrefix.
Local Abbreviation entry:=ArithmeticFixedOriginSyntax.entry.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in field r].

Definition compact_map G P D X d
 (recover:derives G (ArithmeticFusedLookupRecovery.lookups P X))
 (high:derives G (ArithmeticTypedOffsetPrefix.mapped P D X d)) :
 derives G (M.middle P D X d).
Proof.
 pose (b:=ArithmeticOffsetLookupSyntax.bound (Q.substitutions P) (Q.scope_bound P)).
 pose proof (push 4 b G _ recover) as hr;unfold raise in hr;rewrite ArithmeticFusedLookupRecovery.lookups_ren in hr.
 pose proof (fresh 4 _ _ _ high) as selected.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro,imp_intro.
 eapply (ArithmeticFusedLookupRecovery.use _ (Q.up_parameters 4 P) (up 4 X) (Var 1) (Var 0)).
 - apply under,under,under;exact hr.
 - eapply imp_elim;[eapply imp_elim;[eapply imp_elim;[apply under,under,under;exact selected|
     apply under,under,here]|apply under,here]|apply here].
Defined.

Definition advance G P n D p X d e r m u V I k Y y B
 (anchor:derives G (F.root_data P n D p X (Add d e)))
 (origin:derives G (entry P n D p u V))
 (ask:derives G (H.possible (W.Parameters P n r m) (Add n p) X u V d I k Y y B)):
 derives G (And (F.root_data P n D (Add p d) Y e) (entry P n D (Add p d) y B)).
Proof.
 pose proof (and_left _ _ _ (and_left _ _ _ ask)) as world.
 pose proof (and_right _ _ _ world) as ins.
 pose proof (and_left _ _ _ anchor) as valid.
 pose proof (F.cancel G n k p ltac:(field (and_left _ _ _ world))) as cut.
 assert (paid:derives G (Le (Add (Add p d) e) (Q.amount P))).
 { eapply left_equality;[apply symmetry,ArithmeticAdditionAssociativity.associative|field anchor]. }
 assert (covered:derives G (Le (Add p d) (Q.amount P))).
 { eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact paid]. }
 pose (q:=ArithmeticTypingOffsetReamount.at_amount P d I).
 pose proof (ArithmeticFusedFutureInsertionBinder.admissible _ P d I (Add n p) X k Y valid ins) as mq.
 pose proof (ArithmeticOffsetContextInvariant.valid G (Q.contexts q) I (Add n p) X k Y
   (ArithmeticTypingOffsetSetup.insertion_model _ _ mq) (ArithmeticTypingOffsetSetup.context_conditions _ _ mq) ltac:(field ins)) as stored.
 apply and_intro.
 - unfold F.root_data. apply and_intro;[exact valid|apply and_intro;[field anchor|apply and_intro]].
   + eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ ask))].
     split;[apply ArithmeticAdditionAssociativity.associative|split;[apply eq_reflexivity|exact tt]].
   + apply and_intro;[|exact paid]. eapply compact_map;[field (and_right _ _ _ ask)|].
     eapply (M.mapped G P n D p X d Y k);unfold M.ready.
     repeat first [exact valid|exact cut|field anchor|field stored|
       solve [eapply transitive;[exact covered|exact (ArithmeticTypingOffsetModels.amount_input_bound _ _ valid)]]|apply and_intro].
 - eapply (ArithmeticFusedFutureInsertionFixed.change_entry G P n D p d k u V y B);
   [exact valid|exact cut|exact covered|exact origin|field (and_left _ _ _ ask)|field (and_left _ _ _ ask)].
Defined.
End ArithmeticFusedFixedTrail.
Print Assumptions ArithmeticFusedFixedTrail.compact_map.
Print Assumptions ArithmeticFusedFixedTrail.advance.
