(** One fixed destination for all binder grades occurring in the source.
    Its selected and guarded tables share the actual selector carrier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStructuralCallBounds ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedCompactRows ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticOffsetShiftProgram ArithmeticSelectedStampProgram ArithmeticSelectedStampCases ArithmeticGuardedStampProgram ArithmeticGuardedStampConstructors ArithmeticSelectedGapStorage ArithmeticSelectedGapSyntax ArithmeticSelectedLowerFrame.
Module ArithmeticGuardedShiftStorage.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation scalar:=ArithmeticSelectedGapStorage.scalar.
Local Abbreviation cost:=ArithmeticSelectedGapStorage.cost.
Definition grade (p:fs) g i:=match i with 8=>g|_=>p i end.
Definition span p:=scalar (grade p (p 0)).
Definition guardcost p:=let w:=span p in ArithmeticGuardedStampProgram.query w w w.
Definition capacity p:=Add (cost (grade p (p 0))) (guardcost p).
Record tables G (p:fs):=Tables { ranking:derives G (ArithmeticRankedRedexCases.model_at p);
 offset_model:derives G (ArithmeticOffsetShiftProgram.model (p 4) (p 5) (Succ(p 4)) (p 6) (Succ(p 4)));
 selector:derives G (ArithmeticSelectedStampProgram.model (p 9) (p 5) (Succ(p 4)) (p 10));
 original_selector:derives G (ArithmeticSelectedStampProgram.model (p 11) (p 14) (Succ(p 13)) (p 12));
 original_syntax:derives G (ArithmeticCheckerFacts.model (p 13) (p 14) (Succ(p 13)));
 syntax:derives G (ArithmeticCheckerFacts.model (p 4) (p 5) (Succ(p 4)));
 source_model:derives G (ArithmeticGuardedStampProgram.model (p 11) (p 12) (Succ(p 11)) (p 15));
 destination_model:derives G (ArithmeticGuardedStampProgram.model (p 9) (p 10) (Succ(p 9)) (p 16));
 room:derives G (Le (capacity p) (p 9)) }.
Arguments ranking {G p} _.
Arguments offset_model {G p} _.
Arguments selector {G p} _.
Arguments original_selector {G p} _.
Arguments original_syntax {G p} _.
Arguments syntax {G p} _.
Arguments source_model {G p} _.
Arguments destination_model {G p} _.
Arguments room {G p} _.
Definition lift G p K f (v:ext G K f) (T:tables G p):tables K (ren f p).
Proof.
 constructor;[pose proof (v _ (ranking T)) as z;unfold ArithmeticRankedRedexCases.model_at in z;rewrite ArithmeticRankedRedexProgram.model_rename in z;exact z|pose proof (v _ (offset_model T)) as z;rewrite ArithmeticOffsetShiftProgram.model_rename in z;exact z|pose proof (v _ (selector T)) as z;rewrite ArithmeticSelectedStampProgram.model_rename in z;exact z|pose proof (v _ (original_selector T)) as z;rewrite ArithmeticSelectedStampProgram.model_rename in z;exact z|pose proof (v _ (original_syntax T)) as z;rewrite ArithmeticCheckerFacts.model_rename in z;exact z|pose proof (v _ (syntax T)) as z;rewrite ArithmeticCheckerFacts.model_rename in z;exact z|pose proof (v _ (source_model T)) as z;rewrite ArithmeticGuardedStampProgram.model_rename in z;exact z|pose proof (v _ (destination_model T)) as z;rewrite ArithmeticGuardedStampProgram.model_rename in z;exact z|exact (v _ (room T))].
Defined.
Definition grade_room G p g (T:tables G p) (B:derives G (Le g (p 0))):derives G (Le (cost (grade p g)) (p 9)).
Proof.
 assert (le:derives G (Le (scalar (grade p g)) (span p))) by (unfold scalar,span,ArithmeticSelectedGapStorage.scalar,ArithmeticSelectedGapSyntax.width,grade;apply ArithmeticAdditionOrder.right_monotone,ArithmeticAdditionOrder.right_monotone;exact B).
 eapply transitive;[|exact (room T)];eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];unfold cost,ArithmeticSelectedGapStorage.cost,ArithmeticSelectedStampProgram.query,invoke;cbn [tuple_term];repeat apply ArithmeticStructuralCallBounds.pair_monotone;first [exact le|apply reflexive].
Defined.
Definition lower G p g (T:tables G p) (B:derives G (Le g (p 0))):ArithmeticSelectedLowerFrame.tables G (grade p g).
Proof. constructor;[constructor;[exact (offset_model T)|exact (selector T)|exact (grade_room _ _ _ T B)]|exact (original_selector T)|exact (original_syntax T)|exact (syntax T)]. Defined.
Theorem install G p q (s:fs) (T:tables G p) (L:forall i,i<ArithmeticGuardedStampConstructors.arity q->derives G (Le (s i) (span p)))
 (N:derives G (Le (s 0) (span p))) (U:derives G (Le (ArithmeticGuardedStampProgram.source q s) (span p)))
 (B:derives G (Le (ArithmeticGuardedStampProgram.stamp q s) (span p)))
 (D:ArithmeticGuardedStampConstructors.data G (p 9) (p 16) q s) (C:ArithmeticGuardedStampConstructors.bound_body G (p 9) (p 10) q s):
 derives G (ArithmeticGuardedStampProgram.guarded (p 16) (p 9) (s 0) (ArithmeticGuardedStampProgram.source q s) (ArithmeticGuardedStampProgram.stamp q s)).
Proof.
 assert (gc:derives G (Le (guardcost p) (p 9))) by (eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact (room T)]).
 eapply ArithmeticGuardedStampConstructors.install;[exact (destination_model T)| | |exact D|exact C].
 - intros i e;eapply transitive;[exact (L i e)|];eapply transitive;[exact (ArithmeticCallBounds.call_field G Context (repeat (span p) 3) 0)|exact gc].
 - eapply transitive;[|exact gc];unfold ArithmeticGuardedStampConstructors.head_code,guardcost,ArithmeticGuardedStampProgram.query,invoke;cbn [tuple_term];repeat apply ArithmeticStructuralCallBounds.pair_monotone;first [apply reflexive|assumption].
Defined.
End ArithmeticGuardedShiftStorage.
Print Assumptions ArithmeticGuardedShiftStorage.lower.
