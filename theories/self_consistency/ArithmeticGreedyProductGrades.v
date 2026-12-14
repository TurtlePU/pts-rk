(** Use lower-rank normalizations on either component of two product
    classifiers joined by genuine greedy histories. Both the literal normal
    component and its numeric grade agree, including underneath the binder. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticParallelPassObservation ArithmeticGreedyNormalMembership ArithmeticGreedyProductProjection ArithmeticGreedyProductCompatibility ArithmeticGreedyLowerClassifier.
Module ArithmeticGreedyProductGrades.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticGreedyNormalMembership.ArithmeticGreedyNormalMembership.
Definition depth (body:bool) n:=if body then Succ n else n.
Definition select (body:bool) (A B:term):=if body then B else A.
Record reading G P r n D t a s d k L:Type:=Read {
  term_models:derives G (conditions P);pass_model:derives G (frame r);
  normal_term:derives G (normal P n a);formation:derives G (sorted P n D a s d);
  history:derives G (journey r n t a k L)}.
Definition move_read G P r n D t a s d k L K f (m:forall X,derives G X->derives K (rename_formula f X)) (H:reading G P r n D t a s d k L):reading K (rename_parameters f P) (ren f r) (rename_term f n) (rename_term f D) (rename_term f t) (rename_term f a) (rename_term f s) (rename_term f d) (rename_term f k) (rename_term f L).
Proof. destruct H as [M F V A C];constructor;[pose proof (m _ M) as Z;rewrite conditions_rename in Z;exact Z|pose proof (m _ F) as Z;rewrite frame_rename in Z;exact Z|pose proof (m _ V) as Z;rewrite normal_rename in Z;exact Z|pose proof (m _ A) as Z;rewrite sorted_rename in Z;exact Z|pose proof (m _ C) as Z;rewrite journey_rename in Z;exact Z]. Defined.
Definition part G side p q n A B C D c d a b i j k l I J K L left_digits right_digits P Q r v env av bv ga gb (M:derives G (frame p)) (N:derives G (frame q)) (Z:derives G (ArithmeticGreedyProductCompatibility.both (p 0) (p 5) (q 0) (q 5) n A B C D c d i j I J K L)) (U:reading G P r (depth side n) env (select side A B) a av ga k left_digits) (V:reading G Q v (depth side n) env (select side C D) b bv gb l right_digits):derives G (And (Eq a b) (Eq ga gb)).
Proof.
 destruct U as [MP MR FA SA HA];destruct V as [MQ MV FB SB HB].
 destruct side;
 [eapply (ArithmeticGreedyLowerClassifier.grades G P Q p q r v (Succ n) env B D d a b av bv ga gb i j k l J L left_digits right_digits)|
 eapply (ArithmeticGreedyLowerClassifier.grades G P Q p q r v n env A C c a b av bv ga gb i j k l I K left_digits right_digits)];
 try assumption;constructor;try assumption.
 - eapply and_left;eapply and_right;exact Z.
 - do 3 eapply and_right;exact Z.
 - eapply and_left;exact Z.
 - eapply and_left;do 2 eapply and_right;exact Z.
Defined.
Lemma depth_rename side n f:rename_term f (depth side n)=depth side (rename_term f n).
Proof. destruct side;reflexivity. Qed.
Lemma select_rename side A B f:rename_term f (select side A B)=select side (rename_term f A) (rename_term f B).
Proof. destruct side;reflexivity. Qed.
Theorem component G side p q r v P Q n env A B C D y z a b av bv ga gb i j k l left_digits right_digits (M:derives G (frame p)) (N:derives G (frame q)) (F:derives G (ArithmeticGreedyProductProjection.projected (p 0) (p 5) n A B y i)) (H:derives G (ArithmeticGreedyProductProjection.projected (q 0) (q 5) n C D z j)) (E:derives G (Eq y z)) (U:reading G P r (depth side n) env (select side A B) a av ga k left_digits) (V:reading G Q v (depth side n) env (select side C D) b bv gb l right_digits):derives G (And (Eq a b) (Eq ga gb)).
Proof.
 eapply (ArithmeticGreedyProductCompatibility.common G (p 0) (p 5) (q 0) (q 5) n A B C D y z i j);[exact F|exact H|exact E|].
 intros S0 f c d I J K L m Z;pose proof (move_read _ _ _ _ _ _ _ _ _ _ _ S0 f m U) as U0;pose proof (move_read _ _ _ _ _ _ _ _ _ _ _ S0 f m V) as V0;rewrite depth_rename,select_rename in U0,V0.
 pose proof (m _ M) as mm;rewrite frame_rename in mm;pose proof (m _ N) as nn;rewrite frame_rename in nn;cbn [rename_formula].
 eapply (part S0 side (ren f p) (ren f q) _ _ _ _ _ c d _ _ _ _ _ _ I J K L (rename_term f left_digits) (rename_term f right_digits));[exact mm|exact nn|exact Z|exact U0|exact V0].
Qed.
End ArithmeticGreedyProductGrades.
Print Assumptions ArithmeticGreedyProductGrades.component.
