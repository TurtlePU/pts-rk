(** Eliminate the old-source classifier to obtain the strict domain rank
    decrease. Classification is derived from the recursive head-change law. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticDomainDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedReplacementSyntax ArithmeticTypedProductGrades ArithmeticTypedEnvironment.
Module ArithmeticTypedRankDescent.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition classified_bounds G P r k C A B a av b bv
 (MP:derives G (conditions P))
 (HA:derives G (ArithmeticHereditaryNormalSyntax.normal P k A))
 (TA:derives G (typing P k C A (unary TSort a)))
 (TB:derives G (typing P (Succ k) (binary GExtend C A) B (unary TSort b)))
 (NA:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;av]))
 (NB:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [b;bv]))
 (HC:derives G (classified P r k C (binary TPi A B))) :
 derives G (ArithmeticTypedProductGrades.bounds av bv r).
Proof.
 pose proof (push 2 (range P) G _ MP) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 (range P) G _ HA) as PH;unfold raise in PH;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in PH.
 pose proof (push 2 (range P) G _ TA) as PTA;unfold raise in PTA;rewrite typing_rename,ArithmeticArgumentPruning.unary_rename in PTA.
 pose proof (push 2 (range P) G _ TB) as PTB;unfold raise in PTB;rewrite typing_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in PTB;cbn [rename_term] in PTB.
 pose proof (push 2 (range P) G _ NA) as PNA;unfold raise in PNA;rewrite fact_rename in PNA;cbn [map rename_term] in PNA.
 pose proof (push 2 (range P) G _ NB) as PNB;unfold raise in PNB;rewrite fact_rename in PNB;cbn [map rename_term] in PNB.
 unfold classified in HC;eapply eliminate;[|exact HC].
 unfold raise;rewrite ArithmeticTypedProductGrades.bounds_rename.
 eapply ArithmeticTypedProductGrades.rank_bound.
 - eapply ArithmeticTypedProductGrades.product_bounds;
   [eapply original_model;relax PM|eapply normal_model;relax PM|relax PH|relax PTA|relax PTB|relax PNA|relax PNB|
    eapply and_left;apply here|].
   unfold up;rewrite ArithmeticBinaryConstructors.binary_rename.
   eapply and_right;eapply and_right;apply here.
 - eapply and_left;eapply and_right;apply here.
Defined.
Definition head_change_bounds G P r k C f A B Ann t a av b bv
 (MP:derives G (conditions P))
 (HA:derives G (ArithmeticHereditaryNormalSyntax.normal P k A))
 (TA:derives G (typing P k C A (unary TSort a)))
 (TB:derives G (typing P (Succ k) (binary GExtend C A) B (unary TSort b)))
 (NA:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;av]))
 (NB:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [b;bv]))
 (HF:derives G (Not (lambda f)))
 (HH:derives G (ArithmeticTypedReplacementSyntax.head_change P r k C f (binary TPi A B) (binary TLam Ann t))) :
 derives G (ArithmeticTypedProductGrades.bounds av bv r).
Proof.
 eapply classified_bounds;[exact MP|exact HA|exact TA|exact TB|exact NA|exact NB|].
 eapply imp_elim;[eapply imp_elim;[exact HH|exact HF]|apply ArithmeticTypedEnvironment.lambda_intro].
Defined.
Definition rank_zero_impossible G av bv (HB:derives G (ArithmeticTypedProductGrades.bounds av bv Zero)) : derives G Bot.
Proof.
 eapply imp_elim;[apply successor_impossible|eapply transitive;[eapply and_left;exact HB|apply zero]].
Defined.
End ArithmeticTypedRankDescent.
Print Assumptions ArithmeticTypedRankDescent.classified_bounds.
Print Assumptions ArithmeticTypedRankDescent.head_change_bounds.
Print Assumptions ArithmeticTypedRankDescent.rank_zero_impossible.
