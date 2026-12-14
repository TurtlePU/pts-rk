(** A preceding-rank normalization supplies two normal outputs and their
    source typings. Any actual common greedy reduct of the raw classifiers
    suffices to identify those outputs and their numerical formation grades. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation ArithmeticGreedyNormalMembership ArithmeticGreedyJoinedNormals ArithmeticGreedyClassifierGrades.
Module ArithmeticGreedyLowerClassifier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticGreedyNormalMembership.ArithmeticGreedyNormalMembership.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Record paths G p q r v n x y z a b i j k l I J K L:Type:=Paths{
  common_left_model:derives G (frame p);common_right_model:derives G (frame q);
  lower_left_model:derives G (frame r);lower_right_model:derives G (frame v);
  common_left:derives G (journey p n x z i I);common_right:derives G (journey q n y z j J);
  lower_left:derives G (journey r n x a k K);lower_right:derives G (journey v n y b l L)}.
Local Ltac carry m H law:=let h:=fresh in pose proof (m _ H) as h;rewrite law in h;exact h.
Theorem values G P Q p q r v n x y z a b i j k l I J K L (M:derives G (conditions P)) (N:derives G (conditions Q)) (FA:derives G (normal P n a)) (FB:derives G (normal Q n b)) (H:paths G p q r v n x y z a b i j k l I J K L):derives G (Eq a b).
Proof.
 destruct H as [mp mq mr mv cx cy ax yb]. apply (ArithmeticGreedyClassifierGrades.with_normal G P n a);[exact M|exact FA|].
 intros C f s m ms fa;pose proof (m _ N) as nn;rewrite conditions_rename in nn;pose proof (m _ FB) as fb;rewrite normal_rename in fb.
 apply (ArithmeticGreedyClassifierGrades.with_normal C (rename_parameters f Q) (rename_term f n) (rename_term f b));[exact nn|exact fb|].
 intros C1 g t m1 mt ft;pose (h:=fun i=>g (f i));assert (m2:ext G C1 h) by (intros A H;unfold h;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact (m1 _ (m _ H))).
 cbn [rename_formula];rewrite !ArithmeticEquality.rename_term_comp;pose proof (m1 _ fa) as fs;rewrite fixed_rename,!ArithmeticEquality.rename_term_comp in fs;rewrite !ArithmeticEquality.rename_term_comp in ft.
 eapply (ArithmeticGreedyJoinedNormals.joined C1 (ren h p) (ren h q) (ren h r) (ren h v) (ren g s) t (rename_term h n) (rename_term h x) (rename_term h y) (rename_term h z) (rename_term h a) (rename_term h b));
 [carry m2 mp frame_rename|carry m2 mq frame_rename|carry m2 mr frame_rename|carry m2 mv frame_rename|carry m1 ms frame_rename|exact mt|exact fs|exact ft|carry m2 cx journey_rename|carry m2 cy journey_rename|carry m2 ax journey_rename|carry m2 yb journey_rename].
Qed.
Theorem grades G P Q p q r v n D x y z a b av bv d e i j k l I J K L (M:derives G (conditions P)) (N:derives G (conditions Q)) (FA:derives G (normal P n a)) (FB:derives G (normal Q n b)) (DA:derives G (sorted P n D a av d)) (DB:derives G (sorted Q n D b bv e)) (H:paths G p q r v n x y z a b i j k l I J K L):derives G (And (Eq a b) (Eq d e)).
Proof. pose proof (values G P Q p q r v n x y z a b i j k l I J K L M N FA FB H) as eqv;apply and_intro;[exact eqv|exact (ArithmeticGreedyClassifierGrades.agree G P Q n D a b av bv d e M N eqv DA DB)]. Qed.
End ArithmeticGreedyLowerClassifier.
Print Assumptions ArithmeticGreedyLowerClassifier.grades.
