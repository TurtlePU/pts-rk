From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticReadbackParallelWorld ArithmeticReadbackParallelCriterion StructuralCodes ArithmeticBinaryConstructors ArithmeticCheckerProgram ArithmeticReadbackNodeCases ArithmeticParallelPassObservation ArithmeticParallelPassBounds ArithmeticReadbackParallelNode ArithmeticReadbackParallelDigits ArithmeticReadbackParallelLeaves ArithmeticReadbackParallelAtomic ArithmeticReadbackParallelNormal ArithmeticNormalReductionInvariant ArithmeticNormalHistorySyntax ArithmeticParallelPassNormal ArithmeticWorkerBodyParallelProgram ArithmeticTypedEnvironmentSyntax ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticReadbackParallelChildren.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticReadbackParallelWorld.ArithmeticReadbackParallelWorld ArithmeticReadbackParallelCriterion.ArithmeticReadbackParallelCriterion.
Import ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation first:=ArithmeticReadbackNodeCases.first_normal.
Local Abbreviation kind:=ArithmeticReadbackNodeCases.normal.
Local Abbreviation bin q:= (binary (tag q)).
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Record track G p (v:nat->term) q:Type:=Track {
 kit:settings G p; norm:derives G (viewed p);
 parent:derives G (history p (v 0) (bin q (v 1) (v 2)) (v 3) (v 6));
 left:derives G (history p (v 0) (v 1) (v 4) (v 7));
 right:derives G (history p (next q (v 0)) (v 2) (v 5) (v 8));
 left_result:derives G (result p (first q) (v 0) (v 9) (v 4) (v 7));
 right_result:derives G (result p true (next q (v 0)) (v 10) (v 5) (v 8))}.
Arguments kit {G p v q} _. Arguments norm {G p v q} _. Arguments parent {G p v q} _. Arguments left {G p v q} _. Arguments right {G p v q} _. Arguments left_result {G p v q} _. Arguments right_result {G p v q} _.
Definition shift_track G p v q K f (m:mv G K f) (T:track G p v q):track K (ren f p) (ren f v) q.
Proof. destruct T as [F N H A B C D];constructor;[exact (lift _ _ _ _ m F)| | | | | |].
 - pose proof (m _ N) as z;rewrite viewed_rename in z;exact z.
 - pose proof (m _ H) as z;rewrite history_rename,binary_rename in z;exact z.
 - pose proof (m _ A) as z;rewrite history_rename in z;exact z.
 - pose proof (m _ B) as z;rewrite history_rename,next_rename in z;exact z.
 - pose proof (m _ C) as z;rewrite result_rename in z;exact z.
 - pose proof (m _ D) as z;rewrite result_rename,next_rename in z;exact z.
Defined.
Definition shape G p v q i z x y (T:track G p v q) (I:derives G (Le i (p 10))) (D:derives G (digit p (v 6) i z)) (A:derives G (digit p (v 7) i x)) (B:derives G (digit p (v 8) i y)):derives G (Eq z (bin q x y)).
Proof.
 pose (w:=world p);eapply (ArithmeticReadbackParallelDigits.aligned G w w w q (v 0) (p 10) (v 6) (v 7) (v 8) i z x y (v 3) (v 4) (v 5) (bin q (v 1) (v 2)) (v 1) (v 2));[exact (frame _ _ (kit T))|exact (frame _ _ (kit T))|exact (frame _ _ (kit T))|exact (parent T)|exact (left T)|exact (right T)|exact I|exact D|exact A|exact B|apply eq_reflexivity|].
 intros K f m j a J DA;destruct q;[apply eq_reflexivity|apply eq_reflexivity|].
 pose proof (and_right _ _ _ (left_result T)) as a0;change (derives G (heads p (v 7))) in a0;pose proof (m _ a0) as aa;rewrite heads_rename in aa.
 eapply (head_use K (ren f p) _ j a aa J);unfold digit,ren;rewrite <-ArithmeticParallelPassBounds.runs_rename;exact DA.
Defined.
Definition compare G p v q (T:track G p v q):derives G (Imp (fixed p (v 0) (v 3)) (Eq (v 3) (bin q (v 9) (v 10)))).
Proof.
 pose proof (shape G p v q Zero (v 3) (v 4) (v 5) T (zero _ _) (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ (parent T)) (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ (left T)) (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ (right T))) as e.
 apply imp_intro;pose proof (ArithmeticNormalReductionInvariant.move (fixed p (v 0) (v 3)::G) (p 18) (p 22) (v 0) (v 0) (v 3) (bin q (v 4) (v 5)) (eq_reflexivity _ (v 0)) (under _ _ _ e) (here _ _)) as z.
 eapply transitivity;[apply under;exact e|apply binary_equal].
 - eapply imp_elim;[apply under;eapply and_left;exact (left_result T)|]. exact (ArithmeticReadbackParallelNormal.first _ q (p 19) (p 20) (p 21) (p 18) (p 22) _ _ _ (under _ _ _ (norm T)) z).
 - eapply imp_elim;[apply under;eapply and_left;exact (right_result T)|]. exact (ArithmeticReadbackParallelNormal.second _ q (p 19) (p 20) (p 21) (p 18) (p 22) _ _ _ (under _ _ _ (norm T)) z).
Defined.
Definition at_head G p v q i z (T:track G p v q) (I:derives G (Le i (p 10))) (D:derives G (digit p (v 6) i z)):
 derives G (if kind q then Eq Zero Zero else Not(ArithmeticTypedEnvironmentSyntax.lambda z)).
Proof.
 eapply (choose_digit G p (v 7) i);intros K f m x X;pose proof (shift_track _ _ _ _ _ _ m T) as tt0.
 eapply (choose_digit K (ren f p) (rename_term f (v 8)) (rename_term f i));intros C g h y Y;pose proof (shift_track _ _ _ _ _ _ h tt0) as tt1.
 pose proof (h _ (m _ D)) as dz;rewrite !digit_rename in dz;pose proof (h _ X) as dx;rewrite digit_rename in dx.
 pose proof (shape _ _ _ _ _ _ _ _ tt1 (h _ (m _ I)) dz dx Y) as eq.
 destruct q;[|apply eq_reflexivity|];cbn [kind ArithmeticReadbackNodeCases.normal];unfold Not;cbn [rename_formula];rewrite !ArithmeticTypedEnvironmentSyntax.lambda_rename;apply (ArithmeticReadbackParallelAtomic.head_by_equality _ _ _ eq);
 [exact (ArithmeticParallelPassNormal.rigid_neutral _ ArithmeticWorkerBodyParallelProgram.ProductHead _ _)|exact (ArithmeticParallelPassNormal.rigid_neutral _ ArithmeticWorkerBodyParallelProgram.ApplicationHead _ _)].
Defined.
Definition conclude G p v q (T:track G p v q):derives G (result p (kind q) (v 0) (bin q (v 9) (v 10)) (v 3) (v 6)).
Proof.
 apply and_intro;[exact (compare _ _ _ _ T)|]. destruct q;[|apply eq_reflexivity|];apply head_intro;intros K f m i z I D;
 first [exact (at_head K (ren f p) (ren f v) PiNode i z (shift_track _ _ _ _ _ _ m T) I D)|exact (at_head K (ren f p) (ren f v) AppNode i z (shift_track _ _ _ _ _ _ m T) I D)].
Defined.
End ArithmeticReadbackParallelChildren.
Print Assumptions ArithmeticReadbackParallelChildren.conclude.
