(** The two original binder clauses of the outer weighted stage. The three
    typing positions use strictly earlier rows of the same configured box. *)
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
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedIndexedProductClause.
Module ArithmeticFusedOuterBinderBranches.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Module E:=ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module R:=ArithmeticFusedIndexedMemoryFamily.ArithmeticFusedIndexedMemoryFamily.
Module I:=ArithmeticTypedFamilyInvariant.ArithmeticTypedFamilyInvariant.
Module T:=ArithmeticTypingRowDescent.ArithmeticTypingRowDescent.
Local Abbreviation rn:=rename_term. Local Abbreviation pf:=ArithmeticFusedFutureFamilyInstance.family.
Local Abbreviation configured:=ArithmeticFusedFutureFamilySetup.configured. Local Abbreviation src:=ArithmeticFusedMemorySource.Retained.
Local Abbreviation reserve:=ArithmeticFusedSourceRange.reserve. Local Abbreviation x0:=ArithmeticFusedCapturedNumerics.carrier.
Local Abbreviation seed:=ArithmeticFusedFramedFunding.seed. Local Abbreviation sort:=(unary TSort). Local Abbreviation ext:=(binary GExtend).
Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam).
Local Abbreviation logical O s k n w e Z g:=(ArithmeticFusedOuterBinderSource.logical O s (ArithmeticFusedFutureBinderFamily.source_parameters k n e Zero Zero) w Z g).
Lemma logical_ren O s k n w e Z g f:I.rename_family R.schema f (logical O s k n w e Z g)=
 logical (rename_parameters f O) (E.move_setup f s) (rn f k) (rn f n) (rn f w) (rn f e) (rn f Z) (rn f g).
Proof.
 change (ArithmeticFusedMemoryFamily.Family (ArithmeticFusedGradedFamily.Family
 (ArithmeticFusedFutureFrameFamily.ren f (pf s k n w e Z)) (rn f (seed s)) (rn f g)) (rename_parameters f O)=logical (rename_parameters f O) (E.move_setup f s) (rn f k) (rn f n) (rn f w) (rn f e) (rn f Z) (rn f g)).
 rewrite ArithmeticFusedFutureFamilyInstance.family_ren,ArithmeticFusedOuterGrade.seed_ren;reflexivity.
Qed.
Definition observer G O s (price:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) (E.width s))):
 derives G (Le (normal_bound O) (x0 s)).
Proof.
 eapply transitive;[apply ArithmeticFusedFutureSourceReserve.normal|];eapply transitive;[apply ArithmeticOffsetIdentityBudget.seed_price|].
 eapply transitive;[exact price|]. unfold ArithmeticFusedCapturedNumerics.carrier,ArithmeticFusedFutureObserverChoice.reentry,ArithmeticFusedReentryCarrier.numerics.
 eapply transitive;[|apply ArithmeticFusedZeroSelection.component;do 3 apply ArithmeticFusedZeroSelection.further;apply ArithmeticFusedZeroSelection.first].
 unfold ArithmeticFusedFutureObserverChoice.input;ArithmeticFusedZeroSelection.pick.
Defined.
Definition index G s g j (bg:derives G (Le (Add g (Succ j)) (T.carrier (E.origin s)))):derives G (Le g (x0 s)).
Proof.
 eapply transitive;[eapply ArithmeticDiscreteOrder.reflects;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|
   exact (ArithmeticFusedPathBudget.descend _ _ _ _ bg)]|].
 eapply transitive;[apply ArithmeticFusedFutureSourceReserve.normal|].
 eapply transitive;[|apply ArithmeticFusedCapturedNumerics.base_carrier].
 unfold ArithmeticFusedCapturedNumerics.base,ArithmeticFusedFutureBinderChoice.base,ArithmeticFusedReentryCarrier.base;ArithmeticFusedZeroSelection.pick.
Defined.
Definition child G O s k0 n0 w cash Z M g e j T0 L (binder:bool) k C t A
 (ih:derives G (R.rows false (pf s k0 n0 w cash Z) (src (seed s) O) M cash j))
 (st:derives G (T.state (E.origin s) j T0 L)) (bt:derives G (Le T0 (T.pool_limit (E.origin s)))) (bl:derives G (Le L (T.pool_limit (E.origin s))))
 (space:derives G (Le (reserve e M (Succ j)) cash)) (dep:derives G (Le (Add g (Succ j)) (T.carrier (E.origin s))))
 (typed:derives G (fact L (T.carrier (E.origin s)) (slot Typing) [k;C;t;A])):
 derives G (R.spec (ArithmeticFusedOuterBinderInputs.family O s (ArithmeticFusedFutureBinderFamily.source_parameters k0 n0 e k C) w Z
 (if binder then Succ g else g)) k C t A).
Proof.
 eapply (R.child G (pf s k0 n0 w cash Z) (src (seed s) O) M cash j T0 L e (if binder then Succ g else g));
 [exact ih|exact st|exact bt|exact bl|exact typed| |].
 - eapply transitive;[apply ArithmeticAdditionOrder.right_monotone,ArithmeticMultiplicationOrder.right_monotone,successor_right,reflexive|exact space].
 - pose proof (ArithmeticFusedStagedSource.child_grades G (pf s k0 n0 w cash Z) g j dep) as gg.
   destruct binder;[exact (and_right _ _ _ gg)|exact (and_left _ _ _ gg)].
Defined.
Definition product G O s k0 n0 w cash Z M j T0 L x e g (F:=pf s k0 n0 w cash Z) (K:=E.origin s)
 (cfg:configured G s k0 n0 w cash Z) (bo:derives G (Le (normal_bound O) (x0 s)))
 (ih:derives G (R.rows false F (src (seed s) O) M cash j))
 (st:derives G (T.state K j T0 L)) (bt:derives G (Le T0 (T.pool_limit K))) (bl:derives G (Le L (T.pool_limit K)))
 (space:derives G (Le (reserve e M (Succ j)) cash)) (dep:derives G (Le (Add g (Succ j)) (T.carrier K)))
 (actual:derives G (ArithmeticTypedFamilyClosure.actual R.schema (logical O s k0 n0 w e Z g) x)):
 branch typing_product G (normal_bound K) (syntax_table K) (Succ (syntax_bound K)) L (T.carrier K) x
 (inst x (I.property R.schema (logical O s k0 n0 w e Z g))).
Proof.
 pose (z:=fun i:nat=>12+i). pose (s':=E.move_setup z s). pose (O':=rename_parameters z O).
 pose proof (ArithmeticTypedFamilyClosure.head R.schema G (logical O s k0 n0 w e Z g) L x typing_product actual) as pt.
 unfold branch,raise;rewrite ArithmeticClauseRenaming.renamed_instance,I.property_rename.
 eapply eq_subst;[eapply and_left;apply here|];rewrite I.property_inst,logical_ren.
 match goal with |- derives ?J0 _=>change (derives J0 (I.at_code R.schema (logical O' s' (rn z k0) (rn z n0) (rn z w) (rn z e) (rn z Z) (rn z g))
 (query Typing [Var 0;Var 1;pi (Var 2) (Var 3);sort (Var 10)]))) end.
 apply I.introduce. match goal with |- derives (?A::?J) _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 12 (normal_bound K) G A);
 pose proof (here J A) as matrix end.
 pose proof (mv _ ih) as ih';unfold R.rows in ih';rewrite ArithmeticFusedStagedDispatch.Source.rows_ren in ih'.
 unfold F in ih';rewrite ArithmeticFusedFutureFamilyInstance.family_ren in ih'.
 match type of ih' with derives ?J0 _=>change (derives J0 (R.rows false (pf s' (rn z k0) (rn z n0) (rn z w) (rn z cash) (rn z Z)) (src (rn z (seed s)) O')
 (rn z M) (rn z cash) (rn z j))) in ih' end;rewrite ArithmeticFusedOuterGrade.seed_ren in ih'.
 pose proof (mv _ st) as st';rewrite T.state_ren in st'.
 pose (cfg':=ArithmeticFusedFutureFamilySetup.transport G _ z s k0 n0 w cash Z mv cfg).
 pose (m':=and_left _ _ _ (ArithmeticFusedFutureFamilySetup.evidence cfg')).
 pose proof (ArithmeticRelativeHornArguments.recursive_premise _ typing_product (syntax_table K) (Succ (syntax_bound K)) L (T.carrier K) x 0
   (slot Typing) [Var 0;Var 1;Var 2;sort (Var 6)] ltac:(cbn;lia) eq_refl matrix) as dt.
 pose proof (ArithmeticFusedIndexedProductClause.original _ (E.origin s') (rn z j) (rn z T0) (rn z L) Typing _ m' st' dt) as dt0.
 pose proof (child _ O' s' (rn z k0) (rn z n0) (rn z w) (rn z cash) (rn z Z) (rn z M) (rn z g) (rn z e) (rn z j) (rn z T0) (rn z L) false _ _ _ _ ih' st' (mv _ bt) (mv _ bl) (mv _ space) (mv _ dep) dt) as dt1.
 pose proof (ArithmeticRelativeHornArguments.recursive_premise _ typing_product (syntax_table K) (Succ (syntax_bound K)) L (T.carrier K) x 1
   (slot ReadN) [Var 0;Var 2;Var 5;Var 4] ltac:(cbn;lia) eq_refl matrix) as rd.
 pose proof (ArithmeticFusedIndexedProductClause.original _ (E.origin s') (rn z j) (rn z T0) (rn z L) ReadN _ m' st' rd) as rd0.
 pose proof (ArithmeticRelativeHornArguments.recursive_premise _ typing_product (syntax_table K) (Succ (syntax_bound K)) L (T.carrier K) x 2
   (slot Typing) [Succ (Var 0);ext (Var 1) (Var 4);Var 3;sort (Var 8)] ltac:(cbn;lia) eq_refl matrix) as ct.
 pose proof (ArithmeticFusedIndexedProductClause.original _ (E.origin s') (rn z j) (rn z T0) (rn z L) Typing _ m' st' ct) as ct0.
 pose proof (child _ O' s' (rn z k0) (rn z n0) (rn z w) (rn z cash) (rn z Z) (rn z M) (rn z g) (rn z e) (rn z j) (rn z T0) (rn z L) true _ _ _ _ ih' st' (mv _ bt) (mv _ bl) (mv _ space) (mv _ dep) ct) as ct1.
 pose proof (ArithmeticRelativeHornArguments.external_premise _ typing_product (syntax_table K) (Succ (syntax_bound K)) L (T.carrier K) x 0 Natural
   [Var 6;Var 7] ltac:(cbn;lia) eq_refl matrix) as ga.
 pose proof (ArithmeticRelativeHornArguments.external_premise _ typing_product (syntax_table K) (Succ (syntax_bound K)) L (T.carrier K) x 1 Natural
   [Var 8;Var 9] ltac:(cbn;lia) eq_refl matrix) as gb.
 pose proof (ArithmeticRelativeHornArguments.external_premise _ typing_product (syntax_table K) (Succ (syntax_bound K)) L (T.carrier K) x 2 Natural
   [Var 10;Var 11] ltac:(cbn;lia) eq_refl matrix) as gc.
 pose proof (ArithmeticRelativeHornArguments.external_premise _ typing_product (syntax_table K) (Succ (syntax_bound K)) L (T.carrier K) x 3 Maximum
   [Succ (Var 7);Var 9;Var 11] ltac:(cbn;lia) eq_refl matrix) as mx.
 eapply (ArithmeticFusedOuterBinderFamily.spec _ O' s' (rn z k0) (rn z n0) (rn z w) (rn z e) (rn z Z) (rn z g)
  (Var 0) (Var 1) false ArithmeticFusedFutureBinderClauses.product_fields (Var 4) (Var 5)).
 - apply (ArithmeticFusedOuterWindow.configure _ _ _ _ _ (rn z cash) _ _ cfg');eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact (mv _ space)].
 - pose proof (mv _ bo) as b;cbn [rename_formula] in b;rewrite ArithmeticFusedCapturedNumerics.carrier_ren in b;exact b.
 - exact (index _ s' (rn z g) (rn z j) (mv _ dep)).
 - exact rd0.
 - intros i;destruct i;first [exact pt|apply eq_reflexivity|exact dt0|exact ct0|exact dt1|exact ct1|exact ga|exact gb|exact gc|exact mx].
Defined.
Definition lambda G O s k0 n0 w cash Z M j T0 L x e g (F:=pf s k0 n0 w cash Z) (K:=E.origin s)
 (cfg:configured G s k0 n0 w cash Z) (bo:derives G (Le (normal_bound O) (x0 s)))
 (ih:derives G (R.rows false F (src (seed s) O) M cash j))
 (st:derives G (T.state K j T0 L)) (bt:derives G (Le T0 (T.pool_limit K))) (bl:derives G (Le L (T.pool_limit K)))
 (space:derives G (Le (reserve e M (Succ j)) cash)) (dep:derives G (Le (Add g (Succ j)) (T.carrier K)))
 (actual:derives G (ArithmeticTypedFamilyClosure.actual R.schema (logical O s k0 n0 w e Z g) x)):
 branch typing_lambda G (normal_bound K) (syntax_table K) (Succ (syntax_bound K)) L (T.carrier K) x
 (inst x (I.property R.schema (logical O s k0 n0 w e Z g))).
Proof.
 pose (z:=fun i:nat=>11+i). pose (s':=E.move_setup z s). pose (O':=rename_parameters z O).
 pose proof (ArithmeticTypedFamilyClosure.head R.schema G (logical O s k0 n0 w e Z g) L x typing_lambda actual) as pt.
 unfold branch,raise;rewrite ArithmeticClauseRenaming.renamed_instance,I.property_rename.
 eapply eq_subst;[eapply and_left;apply here|];rewrite I.property_inst,logical_ren.
 match goal with |- derives ?J0 _=>change (derives J0 (I.at_code R.schema (logical O' s' (rn z k0) (rn z n0) (rn z w) (rn z e) (rn z Z) (rn z g))
 (query Typing [Var 0;Var 1;lam (Var 2) (Var 3);pi (Var 4) (Var 5)]))) end.
 apply I.introduce. match goal with |- derives (?A::?J) _=>pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 11 (normal_bound K) G A);
 pose proof (here J A) as matrix end.
 pose proof (mv _ ih) as ih';unfold R.rows in ih';rewrite ArithmeticFusedStagedDispatch.Source.rows_ren in ih'.
 unfold F in ih';rewrite ArithmeticFusedFutureFamilyInstance.family_ren in ih'.
 match type of ih' with derives ?J0 _=>change (derives J0 (R.rows false (pf s' (rn z k0) (rn z n0) (rn z w) (rn z cash) (rn z Z)) (src (rn z (seed s)) O')
 (rn z M) (rn z cash) (rn z j))) in ih' end;rewrite ArithmeticFusedOuterGrade.seed_ren in ih'.
 pose proof (mv _ st) as st';rewrite T.state_ren in st'.
 pose (cfg':=ArithmeticFusedFutureFamilySetup.transport G _ z s k0 n0 w cash Z mv cfg).
 pose (m':=and_left _ _ _ (ArithmeticFusedFutureFamilySetup.evidence cfg')).
 pose proof (ArithmeticRelativeHornArguments.recursive_premise _ typing_lambda (syntax_table K) (Succ (syntax_bound K)) L (T.carrier K) x 0
   (slot Typing) [Var 0;Var 1;Var 2;sort (Var 7)] ltac:(cbn;lia) eq_refl matrix) as dt.
 pose proof (ArithmeticFusedIndexedProductClause.original _ (E.origin s') (rn z j) (rn z T0) (rn z L) Typing _ m' st' dt) as dt0.
 pose proof (child _ O' s' (rn z k0) (rn z n0) (rn z w) (rn z cash) (rn z Z) (rn z M) (rn z g) (rn z e) (rn z j) (rn z T0) (rn z L) false _ _ _ _ ih' st' (mv _ bt) (mv _ bl) (mv _ space) (mv _ dep) dt) as dt1.
 pose proof (ArithmeticRelativeHornArguments.recursive_premise _ typing_lambda (syntax_table K) (Succ (syntax_bound K)) L (T.carrier K) x 1
   (slot ReadN) [Var 0;Var 2;Var 6;Var 4] ltac:(cbn;lia) eq_refl matrix) as rd.
 pose proof (ArithmeticFusedIndexedProductClause.original _ (E.origin s') (rn z j) (rn z T0) (rn z L) ReadN _ m' st' rd) as rd0.
 pose proof (ArithmeticRelativeHornArguments.recursive_premise _ typing_lambda (syntax_table K) (Succ (syntax_bound K)) L (T.carrier K) x 3
   (slot Typing) [Succ (Var 0);ext (Var 1) (Var 4);Var 5;sort (Var 9)] ltac:(cbn;lia) eq_refl matrix) as ct.
 pose proof (ArithmeticFusedIndexedProductClause.original _ (E.origin s') (rn z j) (rn z T0) (rn z L) Typing _ m' st' ct) as ct0.
 pose proof (child _ O' s' (rn z k0) (rn z n0) (rn z w) (rn z cash) (rn z Z) (rn z M) (rn z g) (rn z e) (rn z j) (rn z T0) (rn z L) true _ _ _ _ ih' st' (mv _ bt) (mv _ bl) (mv _ space) (mv _ dep) ct) as ct1.
 pose proof (ArithmeticRelativeHornArguments.recursive_premise _ typing_lambda (syntax_table K) (Succ (syntax_bound K)) L (T.carrier K) x 5
   (slot Typing) [Succ (Var 0);ext (Var 1) (Var 4);Var 3;Var 5] ltac:(cbn;lia) eq_refl matrix) as body.
 pose proof (ArithmeticFusedIndexedProductClause.original _ (E.origin s') (rn z j) (rn z T0) (rn z L) Typing _ m' st' body) as body0.
 pose proof (child _ O' s' (rn z k0) (rn z n0) (rn z w) (rn z cash) (rn z Z) (rn z M) (rn z g) (rn z e) (rn z j) (rn z T0) (rn z L) true _ _ _ _ ih' st' (mv _ bt) (mv _ bl) (mv _ space) (mv _ dep) body) as body1.
 pose proof (ArithmeticRelativeHornArguments.external_premise _ typing_lambda (syntax_table K) (Succ (syntax_bound K)) L (T.carrier K) x 0 Natural
   [Var 7;Var 8] ltac:(cbn;lia) eq_refl matrix) as ga.
 pose proof (ArithmeticRelativeHornArguments.external_premise _ typing_lambda (syntax_table K) (Succ (syntax_bound K)) L (T.carrier K) x 1 Natural
   [Var 9;Var 10] ltac:(cbn;lia) eq_refl matrix) as gb.
 eapply (ArithmeticFusedOuterBinderFamily.spec _ O' s' (rn z k0) (rn z n0) (rn z w) (rn z e) (rn z Z) (rn z g)
  (Var 0) (Var 1) true ArithmeticFusedFutureBinderClauses.abstraction_fields (Var 4) (Var 6)).
 - apply (ArithmeticFusedOuterWindow.configure _ _ _ _ _ (rn z cash) _ _ cfg');eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact (mv _ space)].
 - pose proof (mv _ bo) as b;cbn [rename_formula] in b;rewrite ArithmeticFusedCapturedNumerics.carrier_ren in b;exact b.
 - exact (index _ s' (rn z g) (rn z j) (mv _ dep)).
 - exact rd0.
 - intros i;destruct i;first [exact pt|apply eq_reflexivity|exact dt0|exact ct0|exact dt1|exact ct1|exact ga|exact gb|exact body0|exact body1].
Defined.
End ArithmeticFusedOuterBinderBranches.
Print Assumptions ArithmeticFusedOuterBinderBranches.product.
Print Assumptions ArithmeticFusedOuterBinderBranches.lambda.
