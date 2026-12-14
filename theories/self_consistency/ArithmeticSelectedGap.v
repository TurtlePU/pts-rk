(** A shifted decoration satisfies every grade test on the unused interval.
    This is the capture-avoidance case for selected occurrences below binders. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticRankStampShiftFrame ArithmeticRankedOccurrenceInduction ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticSelectedStampProgram ArithmeticOffsetShiftProgram ArithmeticSelectedGapSyntax ArithmeticSelectedGapStorage ArithmeticSelectedGapFrame ArithmeticSelectedGapLeaves ArithmeticSelectedGapNodes.
Module ArithmeticSelectedGap.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSelectedGapSyntax.ArithmeticSelectedGapSyntax ArithmeticSelectedGapStorage.ArithmeticSelectedGapStorage ArithmeticSelectedGapFrame.ArithmeticSelectedGapFrame.
Definition literal G p r s k i u (F:state G p r s) (H:derives G (input p k i (source r s) u)):derives G (target p r s i u).
Proof. destruct r as [b|b|b];[exact (ArithmeticSelectedGapLeaves.run _ _ b _ _ _ _ F H)|exact (ArithmeticSelectedGapNodes.run _ _ true b _ _ _ _ F H)|exact (ArithmeticSelectedGapNodes.run _ _ false b _ _ _ _ F H)]. Defined.
Definition local G p (T:tables G p):ArithmeticRankedOccurrenceInduction.local G motive p.
Proof.
 intros r s d n t l g h B ed en et el eg eh C D I O.
 assert (F:state G p r s).
 { constructor;[exact T|exact B| |exact I]. eapply ArithmeticFactTransport.transport;[|exact O];repeat split;first [apply symmetry;assumption|exact tt]. }
 eapply introduce;intros K f v k i u H;pose proof (v _ et) as te;cbn [rename_formula] in te;rewrite ArithmeticRankStampShiftFrame.source_rename in te;
 pose proof (v _ el) as le;cbn [rename_formula] in le;rewrite ArithmeticRankStampShiftFrame.stamp_rename in le.
 pose (q:=ren f p);pose (ss:=ren f s);assert (H':derives K (input q k i (source r ss) u)).
 { apply and_intro;[eapply and_left;exact H|apply and_intro;[eapply and_left;eapply and_right;exact H|]];eapply ArithmeticFactTransport.transport;[|do 2 eapply and_right;exact H];repeat split;first [apply symmetry;exact te|apply eq_reflexivity|exact tt]. }
 pose proof (literal K q r ss k i u (move _ _ _ _ _ _ v F) H') as result.
 eapply ArithmeticFactTransport.transport;[|exact result];repeat split;first [exact le|apply addition;[exact (v _ en)|apply eq_reflexivity]|apply eq_reflexivity|exact tt].
Defined.
Theorem prove G p d n t l g h k i u (M:derives G (model_at p)) (T:tables G p) (O:derives G (entry p d n t l g h)) (H:derives G (input p k i t u)):derives G (out p n i u l).
Proof. eapply (use G p d n t l g h k i u);[eapply (ArithmeticRankedOccurrenceInduction.run G motive p);[exact M|intros K f v;exact (local K (ren f p) (lift G p K f v T))|exact O]|exact H]. Qed.
End ArithmeticSelectedGap.
Print Assumptions ArithmeticSelectedGap.prove.
