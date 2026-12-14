From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticReadbackParallelWorld ArithmeticReadbackParallelCriterion ArithmeticBinaryConstructors ArithmeticCheckerProgram ArithmeticReadbackNodeCases ArithmeticReadbackParallelChildren ArithmeticParallelPassObservation.
Module ArithmeticReadbackParallelConstructors.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticReadbackParallelWorld.ArithmeticReadbackParallelWorld ArithmeticReadbackParallelCriterion.ArithmeticReadbackParallelCriterion.
Import ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation first:=ArithmeticReadbackNodeCases.first_normal.
Local Abbreviation kind:=ArithmeticReadbackNodeCases.normal.
Local Abbreviation bin q:= (binary (tag q)).
Definition complete G p q n f u a b z x y L A B (F:settings G p) (N:derives G (viewed p)) (T:derives G (history p n (bin q f u) z L)) (X:derives G (history p n f x A)) (Y:derives G (history p (next q n) u y B)) (H:derives G (row p (first q) n f a)) (K:derives G (row p true (next q n) u b)):derives G (result p (kind q) n (bin q a b) z L).
Proof.
 pose (v:=fun i:nat=>match i with 0=>n|1=>f|2=>u|3=>z|4=>x|5=>y|6=>L|7=>A|8=>B|9=>a|_=>b end).
 eapply (ArithmeticReadbackParallelChildren.conclude G p v q);constructor;[exact F|exact N|exact T|exact X|exact Y|exact (use _ _ _ _ _ _ _ _ H X)|exact (use _ _ _ _ _ _ _ _ K Y)].
Defined.
Local Ltac carry m H:=let e:=fresh in pose proof (m _ H) as e;repeat first [rewrite history_rename in e|rewrite row_rename in e|rewrite read_rename in e|rewrite viewed_rename in e|rewrite next_rename in e|rewrite binary_rename in e];exact e.
Definition right_child G p q n f u a b cb z x L A (F:settings G p) (N:derives G (viewed p)) (T:derives G (history p n (bin q f u) z L)) (X:derives G (history p n f x A)) (S:derives G (read p true (next q n) u cb b)) (H:derives G (row p (first q) n f a)) (K:derives G (row p true (next q n) u b)):derives G (result p (kind q) n (bin q a b) z L).
Proof.
 eapply (choose G p true (next q n) u cb b _ F S);intros I g m y B Y;rewrite next_rename in Y;rewrite result_rename,binary_rename.
 eapply (complete I (ren g p) q _ _ _ _ _ _ _ y _ _ B);[exact (lift _ _ _ _ m F)|carry m N|carry m T|carry m X|exact Y|carry m H|carry m K].
Defined.
Definition left_child G p q n f u a b ca cb z L (F:settings G p) (N:derives G (viewed p)) (T:derives G (history p n (bin q f u) z L)) (R:derives G (read p (first q) n f ca a)) (S:derives G (read p true (next q n) u cb b)) (H:derives G (row p (first q) n f a)) (K:derives G (row p true (next q n) u b)):derives G (result p (kind q) n (bin q a b) z L).
Proof.
 eapply (choose G p (first q) n f ca a _ F R);intros I g m x A X;rewrite result_rename,binary_rename.
 eapply (right_child I (ren g p) q _ _ _ _ _ (rename_term g cb) _ x _ A);[exact (lift _ _ _ _ m F)|carry m N|carry m T|exact X|carry m S|carry m H|carry m K].
Defined.
Definition node G p q n f u a b ca cb (F:settings G p) (N:derives G (viewed p)) (R:derives G (read p (first q) n f ca a)) (S:derives G (read p true (next q n) u cb b)) (H:derives G (row p (first q) n f a)) (K:derives G (row p true (next q n) u b)):derives G (row p (kind q) n (bin q f u) (bin q a b)).
Proof.
 apply build;intros I g m z L T;rewrite binary_rename in T|-*.
 eapply (left_child I (ren g p) q _ _ _ _ _ (rename_term g ca) (rename_term g cb) z L);[exact (lift _ _ _ _ m F)|carry m N|exact T|carry m R|carry m S|carry m H|carry m K].
Defined.
End ArithmeticReadbackParallelConstructors.
Print Assumptions ArithmeticReadbackParallelConstructors.node.
