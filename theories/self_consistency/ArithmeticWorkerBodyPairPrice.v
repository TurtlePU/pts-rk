(** The polynomial pair of two input terms fits in 23 rows even below the
    fixed tag and polynomial padding constants. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticExponentLaws ArithmeticNumeralDeductions ArithmeticNumeralExponent
 ArithmeticSuccessorDeductions ArithmeticTermTowerBounds.
Module ArithmeticWorkerBodyPairPrice.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Definition pad G w:derives G (Le (numeral 32) (iterate 5 w)).
Proof.
 assert (one:derives G (Le (numeral 1) (iterate 1 w))) by (eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|apply ArithmeticExponentLaws.lower]).
 assert (two:derives G (Le (numeral 2) (iterate 2 w))) by
 (eapply left_equality;[exact (ArithmeticNumeralExponent.power 1 G)|apply ArithmeticExponentLaws.monotone;exact one]).
 assert (four:derives G (Le (numeral 4) (iterate 3 w))) by
 (eapply left_equality;[exact (ArithmeticNumeralExponent.power 2 G)|apply ArithmeticExponentLaws.monotone;exact two]).
 assert (sixteen:derives G (Le (numeral 16) (iterate 4 w))) by
 (eapply left_equality;[exact (ArithmeticNumeralExponent.power 4 G)|apply ArithmeticExponentLaws.monotone;exact four]).
 eapply left_equality;[exact (ArithmeticNumeralExponent.power 5 G)|apply ArithmeticExponentLaws.monotone].
 eapply transitive with (t:=numeral 16);[apply ArithmeticNumeralDeductions.order;lia|exact sixteen].
Defined.
Definition polynomial z x y:=Add (Add z (Mul (Add x y) (Add x y))) x.
Lemma local_height:height (polynomial (Var 2) (Var 0) (Var 1))=9. Proof. reflexivity. Qed.
Definition pair G x y w (X:derives G (Le x w)) (Y:derives G (Le y w)) (Z:derives G (Le (numeral 32) w)):
 derives G (Le (pair_term x y) (iterate 9 w)).
Proof.
 pose (s:=fun i:nat=>match i with 0=>x|1=>y|_=>numeral 32 end).
 assert (env:forall i,derives G (Le (s i) w)) by (intros [|[|i]];[exact X|exact Y|exact Z]).
 exact (expression_bound (polynomial (Var 2) (Var 0) (Var 1)) G s w env).
Defined.
Definition application G x y w (X:derives G (Le x w)) (Y:derives G (Le y w)):derives G (Le (binary TApp x y) (iterate 23 w)).
Proof.
 pose proof (pad G w) as Z.
 assert (p:derives G (Le (pair_term x y) (iterate (9+5) w))) by
 (rewrite iterate_add;apply pair;[eapply transitive;[exact X|apply increasing]|eapply transitive;[exact Y|apply increasing]|exact Z]).
 assert (z:derives G (Le (numeral 32) (iterate (9+5) w))) by
 (eapply transitive;[exact Z|apply height_monotone;lia]).
 change (derives G (Le (pair_term (atom TApp) (pair_term x y)) (iterate (9+(9+5)) w))).
 rewrite iterate_add;apply pair;[eapply transitive;[apply (ArithmeticNumeralDeductions.order 32 8);lia|exact z]|exact p|exact z].
Defined.
End ArithmeticWorkerBodyPairPrice.
Print Assumptions ArithmeticWorkerBodyPairPrice.application.
