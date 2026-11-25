(** Two raw product classifiers with any common greedy descendant determine
    the same independently normalized component and formation grade. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticParallelPassObservation ArithmeticNormalHistorySyntax ArithmeticGreedyProductProjection ArithmeticGreedyProductExposure ArithmeticGreedyProductGrades.
Module ArithmeticGreedyProductClassifier.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticGreedyProductProjection.ArithmeticGreedyProductProjection ArithmeticGreedyProductGrades.ArithmeticGreedyProductGrades.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation Pi:=(binary TPi).
Local Ltac move_input m T :=
 let h:=fresh in pose proof (move_read _ _ _ _ _ _ _ _ _ _ _ _ _ m T) as h;rewrite depth_rename,select_rename in h;exact h.
Theorem right G side p q r v P Q n env A B C D y z a b av bv ga gb i j k l J K L
 (M:derives G (frame p)) (N:derives G (frame q)) (F:derives G (projected (p 0) (p 5) n A B y i))
 (H:derives G (hist (q 0) (q 5) n (Pi C D) z j J)) (E:derives G (Eq y z))
 (U:reading G P r (depth side n) env (select side A B) a av ga k K)
 (V:reading G Q v (depth side n) env (select side C D) b bv gb l L):derives G (And (Eq a b) (Eq ga gb)).
Proof.
 eapply ArithmeticGreedyProductExposure.project;[exact N|exact H|];intros S0 f s m ms Z.
 pose proof (m _ M) as mm;rewrite frame_rename in mm;pose proof (m _ F) as ff;rewrite projected_rename in ff.
 eapply (component S0 side (ren f p) s (ren f r) (ren f v));[exact mm|exact ms|exact ff|exact Z|exact (m _ E)|move_input m U|move_input m V].
Qed.
Theorem agree G side p q r v P Q n env A B C D y z a b av bv ga gb i j k l I J K L
 (M:derives G (frame p)) (N:derives G (frame q)) (F:derives G (hist (p 0) (p 5) n (Pi A B) y i I))
 (H:derives G (hist (q 0) (q 5) n (Pi C D) z j J)) (E:derives G (Eq y z))
 (U:reading G P r (depth side n) env (select side A B) a av ga k K)
 (V:reading G Q v (depth side n) env (select side C D) b bv gb l L):derives G (And (Eq a b) (Eq ga gb)).
Proof.
 eapply ArithmeticGreedyProductExposure.project;[exact M|exact F|];intros S0 f s m ms Z.
 pose proof (m _ N) as nn;rewrite frame_rename in nn;pose proof (m _ H) as hh;rewrite ArithmeticNormalHistorySyntax.history_rename,binary_rename in hh.
 eapply (right S0 side s (ren f q) (ren f r) (ren f v));[exact ms|exact nn|exact Z|exact hh|exact (m _ E)|move_input m U|move_input m V].
Qed.
End ArithmeticGreedyProductClassifier.
Print Assumptions ArithmeticGreedyProductClassifier.agree.
