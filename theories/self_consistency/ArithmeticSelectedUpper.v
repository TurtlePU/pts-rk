(** A shifted decoration retains the original selected grade at its displaced free index. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticRankStampShiftFrame ArithmeticRankedOccurrenceInduction ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticSelectedStampProgram ArithmeticOffsetShiftProgram ArithmeticSelectedGapSyntax ArithmeticSelectedGapStorage ArithmeticSelectedGapFrame ArithmeticSelectedLowerFrame ArithmeticSelectedUpperFrame ArithmeticSelectedUpperSyntax ArithmeticSelectedUpperLeaves ArithmeticSelectedUpperNodes.
Module ArithmeticSelectedUpper.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSelectedUpperSyntax.ArithmeticSelectedUpperSyntax ArithmeticSelectedUpperFrame.ArithmeticSelectedUpperFrame.
Local Abbreviation target:=ArithmeticSelectedGapFrame.target.
Local Abbreviation out:=ArithmeticSelectedGapSyntax.out.
Definition literal G p r s k i u (F:state G p r s) (H:derives G (input p (s 1) (source r s) (stamp r s) k i u)):derives G (target p r s (Add i (p 7)) u).
Proof. destruct r as [b|b|b];[exact (ArithmeticSelectedUpperLeaves.run _ _ b _ _ _ _ F H)|exact (ArithmeticSelectedUpperNodes.run _ _ true b _ _ _ _ F H)|exact (ArithmeticSelectedUpperNodes.run _ _ false b _ _ _ _ F H)]. Defined.
Definition local G p (T:ArithmeticSelectedLowerFrame.tables G p):ArithmeticRankedOccurrenceInduction.local G motive p.
Proof.
 intros r s d n t l g h B ed en et el eg eh C D I O.
 assert (F:state G p r s).
 { constructor;[exact T| |exact I]. constructor;[exact (ArithmeticSelectedLowerFrame.destination T)|exact B|]. eapply ArithmeticFactTransport.transport;[|exact O];repeat split;first [apply symmetry;assumption|exact tt]. }
 eapply introduce;intros K f v k i u H;pose proof (v _ et) as te;cbn [rename_formula] in te;rewrite ArithmeticRankStampShiftFrame.source_rename in te;
 pose proof (v _ el) as le;cbn [rename_formula] in le;rewrite ArithmeticRankStampShiftFrame.stamp_rename in le.
 pose (q:=ren f p);pose (ss:=ren f s);assert (H':derives K (input q (ss 1) (source r ss) (stamp r ss) k i u)).
 { apply and_intro;[eapply and_left;exact H|apply and_intro;[|apply and_intro]].
   - eapply right_equality;[apply symmetry;exact (v _ en)|eapply and_left;eapply and_right;exact H].
   - eapply ArithmeticFactTransport.transport;[|eapply and_left;do 2 eapply and_right;exact H];repeat split;first [apply symmetry;exact (v _ en)|apply symmetry;exact te|apply symmetry;exact le|apply eq_reflexivity|exact tt].
   - eapply ArithmeticFactTransport.transport;[|do 3 eapply and_right;exact H];repeat split;first [apply symmetry;exact te|apply eq_reflexivity|exact tt]. }
 pose proof (literal K q r ss k i u (move _ _ _ _ _ _ v F) H') as result.
 eapply ArithmeticFactTransport.transport;[|exact result];repeat split;first [exact le|apply addition;[exact (v _ en)|apply eq_reflexivity]|apply eq_reflexivity|exact tt].
Defined.
Theorem prove G p d n t l g h k i u (M:derives G (model_at p)) (T:ArithmeticSelectedLowerFrame.tables G p) (O:derives G (entry p d n t l g h)) (H:derives G (input p n t l k i u)):derives G (out p n (Add i (p 7)) u l).
Proof. eapply (use G p d n t l g h k i u);[eapply (ArithmeticRankedOccurrenceInduction.run G motive p);[exact M|intros K f v;exact (local K (ren f p) (ArithmeticSelectedLowerFrame.lift G p K f v T))|exact O]|exact H]. Qed.
End ArithmeticSelectedUpper.
Print Assumptions ArithmeticSelectedUpper.prove.
