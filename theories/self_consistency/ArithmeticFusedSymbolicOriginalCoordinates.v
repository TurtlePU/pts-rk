(** Change the displayed context/length of the original marked application
    using equality inside EA. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticCheckerProgram
 ArithmeticOriginalApplicationOccurrences ArithmeticApplicationGradeDecoration ArithmeticNormalizedApplicationOrigin ArithmeticSelectedStampWitness
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticRankedLookupInterfaces ArithmeticWorkerBodyLabelledLambda
 ArithmeticTypedSourcePackets ArithmeticCheckerFacts ArithmeticTypedVariable ArithmeticContextInsertionSyntax ArithmeticCallSyntax ArithmeticRankedRedexProgram
 ArithmeticMaximumFunctionality ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSymbolicOriginalCoordinates.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation st:=subst_term. Local Abbreviation rn:=rename_term.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Lemma orig_sub X n D t x T s f:subst_formula f (orig X n D t x T s)=orig (sub f X)(st f n)(st f D)(st f t)(st f x)(st f T)(ArithmeticSuperdevelopmentSubstitutionInduction.sub f s).
Proof.
 unfold orig,ArithmeticApplicationGradeDecoration.typed,ArithmeticApplicationGradeDecoration.marked,ArithmeticNormalizedApplicationOrigin.parts,ArithmeticRankedLookupInterfaces.grades,
 ArithmeticWorkerBodyLabelledLambda.sorted,ArithmeticWorkerBodyLabelledLambda.number,ArithmeticMaximumFunctionality.view;
 cbn [subst_formula];repeat first [rewrite ArithmeticSelectedStampWitness.payload_sub|rewrite ArithmeticTypedEnvironmentSyntax.typing_subst|
 rewrite ArithmeticHereditaryNormalSyntax.normal_subst|rewrite ArithmeticTypedSourcePackets.read_subst|rewrite ArithmeticCheckerFacts.fact_subst|
 rewrite ArithmeticContextInsertionSyntax.binary_subst|rewrite ArithmeticTypedVariable.unary_subst];unfold ArithmeticRankedRedexProgram.app_stamp;
 rewrite !ArithmeticCallSyntax.pair_subst;reflexivity.
Qed.
Definition depth G X n m D t x T s (eq:derives G (Eq n m))(I:derives G (orig X n D t x T s)):derives G (orig X m D t x T s).
Proof.
 pose (move:=eq_subst G n m (orig (ren S X)(Var 0)(shift_term D)(shift_term t)(shift_term x)(shift_term T)(fun i=>shift_term(s i)))).
 unfold inst in move;rewrite !orig_sub,!sub_shift,!instantiate_shift_term in move.
 unfold ArithmeticSuperdevelopmentSubstitutionInduction.sub in move;cbn beta in move.
 unfold orig,ArithmeticApplicationGradeDecoration.typed,ArithmeticApplicationGradeDecoration.marked,ArithmeticNormalizedApplicationOrigin.parts in move.
 cbn beta in move;rewrite !instantiate_shift_term in move;exact (move eq I).
Qed.
End ArithmeticFusedSymbolicOriginalCoordinates.
Print Assumptions ArithmeticFusedSymbolicOriginalCoordinates.depth.
