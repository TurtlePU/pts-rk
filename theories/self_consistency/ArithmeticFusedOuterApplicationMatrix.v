(** Eliminate the original fifteen-variable application matrix. All five recursive
    typing premises belong to the strict predecessor table of the outer induction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticMultiplicationOrder ArithmeticAdditionCancellation
 ArithmeticDiscreteOrder ArithmeticFusedPathBudget ArithmeticFusedFutureBinderChoice ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticDomainSyntax ArithmeticFormulaActions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticTypedFamilyInvariant ArithmeticTypedFamilyClosure ArithmeticTypedEnvironmentSyntax ArithmeticTypingRowDescent
 ArithmeticFusedStagedSource ArithmeticFusedStagedDispatch ArithmeticOffsetIdentityBudget ArithmeticFusedFutureObserverChoice ArithmeticFusedMemoryFamily ArithmeticFusedGradedFamily ArithmeticFusedSourceRange ArithmeticFusedIndexedMemoryFamily ArithmeticFusedMemorySource
 ArithmeticFusedFutureSourceReserve ArithmeticFusedZeroSelection ArithmeticFusedCapturedNumerics ArithmeticFusedFutureFrameEntries
 ArithmeticFusedReentryCarrier ArithmeticFusedFutureFrameFamily ArithmeticFusedFutureFamilySetup ArithmeticFusedFutureFamilyInstance ArithmeticFusedOuterWindow
 ArithmeticFusedFutureBinderClauses ArithmeticFusedFutureBinderFamily ArithmeticFusedFutureBinderInputs ArithmeticFusedFramedFunding
 ArithmeticFusedOuterBinderInputs ArithmeticFusedOuterBinderSource ArithmeticFusedOuterBinderFamily ArithmeticFusedOuterGrade
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedIndexedProductClause ArithmeticFusedOuterBinderBranches ArithmeticFusedOuterApplicationChildren ArithmeticFusedFutureApplicationInputs.
Module ArithmeticFusedOuterApplicationMatrix.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Import ArithmeticFusedFutureApplicationInputs.ArithmeticFusedFutureApplicationInputs (child, Domain, Range, Function, Argument, Classifier).
Import ArithmeticFusedOuterApplicationChildren.ArithmeticFusedOuterApplicationChildren
 (stage, move_stage, premises, Premises, Child, ReadArgument, ReadType, NormalType, DomainGrade, CodomainGrade, Substitution).
Local Abbreviation rn:=rename_term. Local Abbreviation pf:=ArithmeticFusedFutureFamilyInstance.family.
Local Abbreviation carrier:=ArithmeticTypingRowDescent.carrier. Local Abbreviation schema:=ArithmeticFusedIndexedMemoryFamily.schema.
Local Abbreviation v0:=ArithmeticFusedFutureBinderFamily.source_parameters.
Local Abbreviation logical O s k n w e Z g:=(ArithmeticFusedOuterBinderSource.logical O s (v0 k n e Zero Zero) w Z g).
Local Abbreviation app:=(binary TApp). Local Abbreviation sort:=(unary TSort). Local Abbreviation pi:=(binary TPi). Local Abbreviation ext:=(binary GExtend).
Definition branch G O s k n w cash Z M j T L x e g
 (b:stage G O s k n w cash Z M j T L e g)
 (solve:forall J f,ArithmeticFusedZeroFrameWitnesses.move G J f->forall (p:nat->term),
   stage J (rename_parameters f O) (ArithmeticFusedFutureFrameEntries.move_setup f s) (rn f k) (rn f n) (rn f w) (rn f cash) (rn f Z) (rn f M) (rn f j) (rn f T) (rn f L) (rn f e) (rn f g)->
   premises J (rename_parameters f (ArithmeticFusedFutureFrameEntries.origin s)) (rn f L) p->
   derives J (ArithmeticFusedIndexedMemoryFamily.spec
     (ArithmeticFusedOuterApplicationChildren.family (rename_parameters f O) (ArithmeticFusedFutureFrameEntries.move_setup f s)
       (rn f k) (rn f n) (rn f w) (rn f e) (rn f Z) (rn f g)) (p 0) (p 1) (app (p 2) (p 3)) (p 6)))
 (K:=ArithmeticFusedFutureFrameEntries.origin s)
 (actual:derives G (ArithmeticTypedFamilyClosure.actual schema (logical O s k n w e Z g) x)):
 ArithmeticRelativeHornCases.branch typing_application G (normal_bound K) (syntax_table K) (Succ (syntax_bound K)) L (carrier K) x
 (inst x (ArithmeticTypedFamilyInvariant.property schema (logical O s k n w e Z g))).
Proof.
 pose (z:=fun i:nat=>15+i).
 pose proof (ArithmeticTypedFamilyClosure.head schema G (logical O s k n w e Z g) L x typing_application actual) as pt.
 unfold ArithmeticRelativeHornCases.branch,raise;rewrite ArithmeticClauseRenaming.renamed_instance,ArithmeticTypedFamilyInvariant.property_rename.
 eapply eq_subst;[eapply and_left;apply here|];rewrite ArithmeticTypedFamilyInvariant.property_inst,ArithmeticFusedOuterBinderBranches.logical_ren.
 match goal with |- derives ?J _=>change (derives J (ArithmeticTypedFamilyInvariant.at_code schema
 (logical (rename_parameters z O) (ArithmeticFusedFutureFrameEntries.move_setup z s) (rn z k) (rn z n) (rn z w) (rn z e) (rn z Z) (rn z g))
 (query Typing [Var 0;Var 1;app (Var 2) (Var 3);Var 6]))) end.
 apply ArithmeticTypedFamilyInvariant.introduce. match goal with |- derives (?A::?J) _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 15 (normal_bound K) G A);
    pose proof (here J A) as matrix end.
 eapply (solve _ z mv Var (move_stage _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv b)).
 constructor;[exact pt| |].
 - intros [i| | |];[destruct i|..].
   + exact (ArithmeticRelativeHornArguments.recursive_premise _ typing_application (syntax_table K) (Succ (syntax_bound K)) L (carrier K) x 3
   (slot Typing) [Var 0;Var 1;Var 4;sort (Var 9)] ltac:(cbn;lia) eq_refl matrix).
   + exact (ArithmeticRelativeHornArguments.recursive_premise _ typing_application (syntax_table K) (Succ (syntax_bound K)) L (carrier K) x 4
   (slot Typing) [Succ (Var 0);ext (Var 1) (Var 4);Var 5;sort (Var 11)] ltac:(cbn;lia) eq_refl matrix).
   + exact (ArithmeticRelativeHornArguments.recursive_premise _ typing_application (syntax_table K) (Succ (syntax_bound K)) L (carrier K) x 0
   (slot Typing) [Var 0;Var 1;Var 2;pi (Var 4) (Var 5)] ltac:(cbn;lia) eq_refl matrix).
   + exact (ArithmeticRelativeHornArguments.recursive_premise _ typing_application (syntax_table K) (Succ (syntax_bound K)) L (carrier K) x 1
   (slot Typing) [Var 0;Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl matrix).
   + exact (ArithmeticRelativeHornArguments.recursive_premise _ typing_application (syntax_table K) (Succ (syntax_bound K)) L (carrier K) x 5
   (slot Typing) [Var 0;Var 1;Var 6;sort (Var 11)] ltac:(cbn;lia) eq_refl matrix).
   + exact (ArithmeticRelativeHornArguments.recursive_premise _ typing_application (syntax_table K) (Succ (syntax_bound K)) L (carrier K) x 6
   (slot Normal) [Var 0;Var 6] ltac:(cbn;lia) eq_refl matrix).
   + exact (ArithmeticRelativeHornArguments.recursive_premise _ typing_application (syntax_table K) (Succ (syntax_bound K)) L (carrier K) x 7
   (slot ReadN) [Var 0;Var 3;Var 7;Var 8] ltac:(cbn;lia) eq_refl matrix).
   + exact (ArithmeticRelativeHornArguments.recursive_premise _ typing_application (syntax_table K) (Succ (syntax_bound K)) L (carrier K) x 8
   (slot ReadN) [Var 0;Var 14;Var 13;Var 6] ltac:(cbn;lia) eq_refl matrix).
 - intros [| |].
   + exact (ArithmeticRelativeHornArguments.external_premise _ typing_application (syntax_table K) (Succ (syntax_bound K)) L (carrier K) x 0
   Natural [Var 9;Var 10] ltac:(cbn;lia) eq_refl matrix).
   + exact (ArithmeticRelativeHornArguments.external_premise _ typing_application (syntax_table K) (Succ (syntax_bound K)) L (carrier K) x 1
   Natural [Var 11;Var 12] ltac:(cbn;lia) eq_refl matrix).
   + exact (ArithmeticRelativeHornArguments.external_premise _ typing_application (syntax_table K) (Succ (syntax_bound K)) L (carrier K) x 2
   Substitute [Zero;Var 8;Var 5;Var 14] ltac:(cbn;lia) eq_refl matrix).
Defined.
End ArithmeticFusedOuterApplicationMatrix.
Print Assumptions ArithmeticFusedOuterApplicationMatrix.branch.
