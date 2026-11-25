From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticGreedyWalkWitness ArithmeticGreedyWalkNode ArithmeticParallelPassViewSyntax ArithmeticParallelPassObservation.
Module ArithmeticGreedyWalkBranches.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Import ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticGreedyWalkWitness.ArithmeticGreedyWalkWitness ArithmeticGreedyWalkNode.ArithmeticGreedyWalkNode.
Local Abbreviation bin q:=(binary (tag q)).
Local Abbreviation obs:=ArithmeticParallelPassObservation.obs.
Local Abbreviation det:=ArithmeticParallelPassViewSyntax.details.
Local Ltac carry m H:=let e:=fresh in pose proof (m _ H) as e;repeat first [rewrite original_rename in e|rewrite traveled_rename in e|rewrite certificate_rename in e|rewrite next_rename in e|rewrite binary_rename in e|rewrite ArithmeticParallelPassObservation.obs_rename in e|rewrite ArithmeticParallelPassViewSyntax.details_rename in e];exact e.
Definition right G p s q X (F:data G p s q) (M:derives G (original p (s 1) X)) (W:derives G (traveled p (s 0) (s 1) (s 4) X))
 (C:derives G (certificate p (next q (s 0)) (s 2) (s 5))):derives G (traveled p (s 0) (bin q (s 1) (s 2)) (s 3) (s 6)).
Proof. eapply (open _ _ _ _ _ _ C);intros K f m Y B Z;rewrite traveled_rename,binary_rename;rewrite next_rename in Z.
 eapply (assembled K (ren f p) (ren f s) q (rename_term f X) Y);[exact (moved _ _ _ _ _ _ m F)|carry m M|carry m W|exact B|exact Z].
Defined.
Definition pair G p s q (F:data G p s q) (L:derives G (certificate p (s 0) (s 1) (s 4))) (R:derives G (certificate p (next q (s 0)) (s 2) (s 5))):derives G (traveled p (s 0) (bin q (s 1) (s 2)) (s 3) (s 6)).
Proof. eapply (open _ _ _ _ _ _ L);intros K f m X M W;rewrite traveled_rename,binary_rename.
 eapply (right K (ren f p) (ren f s) q X);[exact (moved _ _ _ _ _ _ m F)|exact M|exact W|carry m R].
Defined.
Definition node G p q n a b u x y (O:derives G (obs p n (bin q a b) u)) (D:derives G (det p q n a b u x y))
 (L:derives G (certificate p n a x)) (R:derives G (certificate p (next q n) b y)):derives G (certificate p n (bin q a b) u).
Proof. apply with_model;intros K f m X M;rewrite binary_rename in M|-*.
 pose (s:=fun i:nat=>match i with 0=>rename_term f n|1=>rename_term f a|2=>rename_term f b|3=>rename_term f u|4=>rename_term f x|5=>rename_term f y|_=>X end).
 eapply (pair K (ren f p) s q);[constructor;[carry m O|carry m D|exact M]|carry m L|carry m R].
Defined.
End ArithmeticGreedyWalkBranches.
Print Assumptions ArithmeticGreedyWalkBranches.node.
