(** A concrete generated beta at a copied variable. Its stored declaration
    selects both component grades of the caller before the hereditary stamp
    is substituted at the decreased cap. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticRankedSweepBeta ArithmeticRankedCopiedFunction ArithmeticRankedSubstitutionSupply ArithmeticRankedSubstitutionBudget ArithmeticRankedSubstitutionResult ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticRankedCopiedBeta.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition origin (s o:nat->term) (i:nat):=match i with 16=>s 7|18=>s 10|_=>o i end.
Theorem contract G old p s P d h F Y o X (C:ArithmeticRankedSweepBeta.inputs G p s P d (o 12) (o 14))
 (src:ArithmeticRankedCopiedFunction.inputs G F Y (origin s o))
 (tests:derives G (constraints (Application old) s)) (previous:derives G (Le (s 0) (Succ d)))
 (child:derives G (ArithmeticRankedSubstitutionResult.bounds (Succ d) (s 6) (first_flag (Application old) s) h)) (exposed:derives G (Eq h (Succ Zero)))
 (use:forall K f Z,let q:=ren f (ArithmeticRankedSweepBeta.worker p s d) in ext G K f->
 derives K (ArithmeticRankedSubstitutionBudget.graph q (q 22) Z)->derives K (ArithmeticRankedSubstitutionSupply.post q Z)->
 derives K (Le (rename_term f (s 10)) (Succ (rename_term f d)))->derives K (rename_formula f X)):derives G X.
Proof.
 pose proof (ArithmeticRankedSweepBeta.prices G old s d h tests previous child exposed) as pay.
 pose proof (ArithmeticRankedCopiedFunction.matches G F Y (origin s o) src) as equal.
 eapply (ArithmeticRankedSubstitutionSupply.fresh G (ArithmeticRankedSweepBeta.worker p s d) P).
 - eapply ArithmeticRankedSweepBeta.lower;[exact C|eapply and_left;exact pay|exact equal].
 - intros K f Z m model stamp;eapply (use K f Z m model stamp);exact (m _ (and_right _ _ _ pay)).
Qed.
End ArithmeticRankedCopiedBeta.
Print Assumptions ArithmeticRankedCopiedBeta.contract.
