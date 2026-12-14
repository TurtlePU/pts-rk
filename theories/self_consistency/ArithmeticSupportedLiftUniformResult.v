(** The local four-model result fits one global storage reserve. The
    literal result matrix and actual environment witnesses are retained. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup
 ArithmeticTypingOffsetParameters ArithmeticSupportedLiftModelResult ArithmeticBoundedBlockEnlargement
 ArithmeticTreeCodes ArithmeticPairEnvelope ArithmeticJointWorkerIteration ArithmeticJointWorkerReserve ArithmeticJointWorkerStorage.
Module ArithmeticSupportedLiftUniformResult.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticPairEnvelope.ArithmeticPairEnvelope
 ArithmeticSupportedLiftModelResult.ArithmeticSupportedLiftModelResult.
Section Mode.
Variable retained:bool.
Definition package_for M S P Q N L C r m Cb n Db d k E l F A T Z:=exists_block 4 M ((ArithmeticSupportedLiftModelResult.point_for retained) (ArithmeticHereditaryNormalSetup.up_parameters 4 S) (ArithmeticTypingOffsetParameters.up_parameters 4 P) (ArithmeticTypingOffsetParameters.up_parameters 4 Q) (ArithmeticHereditaryNormalSetup.up_parameters 4 N) (up 4 L) (up 4 C) (up 4 r) (up 4 m) (up 4 Cb) (up 4 n) (up 4 Db) (up 4 d) (up 4 k) (up 4 E) (up 4 l) (up 4 F) (up 4 A) (up 4 T) (up 4 Z) (Var 3) (Var 2) (Var 1) (Var 0)).

Lemma package_bounded_for M S P Q N L C r m Cb n Db d k E l F A T Z : bounded (package_for M S P Q N L C r m Cb n Db d k E l F A T Z).
Proof. apply exists_bounded,(ArithmeticSupportedLiftModelResult.point_bounded_for retained). Qed.
Definition enlarge_for G M S P Q N L C r m Cb n Db d k E l F A T Z
 (HM:derives G (Le (storage N L C) M))
 (HP:derives G ((ArithmeticSupportedLiftModelResult.package_for retained) S P Q N L C r m Cb n Db d k E l F A T Z)) :
 derives G (package_for M S P Q N L C r m Cb n Db d k E l F A T Z).
Proof. unfold package_for,ArithmeticSupportedLiftModelResult.package_for in *;eapply ArithmeticBoundedBlockEnlargement.widen;[exact HM|exact HP]. Defined.
Definition uniform_for G B b i h S P Q N L C r m Cb n Db d k E l F A T Z
 (HB:derives G (Le (numeral 5) b)) (HL:derives G (Le (numeral 5) L))
 (HI:derives G (Le (Succ i) h))
 (HS:derives G (envelope (ArithmeticJointWorkerIteration.budget b i) L))
 (HN:derives G (envelope L (ArithmeticHereditaryNormalSetup.worker_bound N)))
 (HC:derives G (envelope L C))
 (HH:derives G (ArithmeticJointWorkerReserve.helpers B b h i N))
 (HP:derives G ((ArithmeticSupportedLiftModelResult.package_for retained) S P Q N L C r m Cb n Db d k E l F A T Z)) :
 derives G (package_for (ArithmeticJointWorkerStorage.reserved B b h) S P Q N L C r m Cb n Db d k E l F A T Z).
Proof. eapply enlarge_for;[exact (ArithmeticJointWorkerStorage.uniform G N B b i h L C HB HL HI HS HN HC HH)|exact HP]. Defined.
End Mode.
Definition package M S P Q N L C r m Cb n Db d k E l F A T Z:=exists_block 4 M (point (ArithmeticHereditaryNormalSetup.up_parameters 4 S) (ArithmeticTypingOffsetParameters.up_parameters 4 P) (ArithmeticTypingOffsetParameters.up_parameters 4 Q) (ArithmeticHereditaryNormalSetup.up_parameters 4 N) (up 4 L) (up 4 C) (up 4 r) (up 4 m) (up 4 Cb) (up 4 n) (up 4 Db) (up 4 d) (up 4 k) (up 4 E) (up 4 l) (up 4 F) (up 4 A) (up 4 T) (up 4 Z) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition package_bounded := package_bounded_for false.
Definition enlarge := enlarge_for false.
Definition uniform := uniform_for false.
End ArithmeticSupportedLiftUniformResult.
Print Assumptions ArithmeticSupportedLiftUniformResult.package_bounded.
Print Assumptions ArithmeticSupportedLiftUniformResult.uniform.
