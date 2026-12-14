(** The original root checker can be enlarged by 177 fixed tower levels while reserving the full cubic source interval. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionAssociativity ArithmeticAdditionCancellation ArithmeticAdditionOrder.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedClauseSyntax ArithmeticBoundedDigitSubstitution ArithmeticBoundedQuantifierBlocks.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticCallCongruence ArithmeticCallSyntax ArithmeticCheckerFacts.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerProgram ArithmeticClauseArguments ArithmeticClauseFormula ArithmeticClauseInvariant.
From PTSrk.SelfConsistency Require Import ArithmeticClauseRenaming ArithmeticCutCubicHeight ArithmeticCutTreeBudget ArithmeticDigitBounds.
From PTSrk.SelfConsistency Require Import ArithmeticDigitSubstitution ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticDomainSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticFiniteSetActions ArithmeticFormulaActions ArithmeticFormulaSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticGroundHornSyntax ArithmeticHalvingDeductions ArithmeticHalvingOrder ArithmeticHereditaryNormalSetup.
From PTSrk.SelfConsistency Require Import ArithmeticHornModelSubstitution ArithmeticLocalAssignments ArithmeticLogicalDeductions ArithmeticModelCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticNumeralDeductions ArithmeticNumericEnvelopes ArithmeticOrderDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalModelExistence ArithmeticPrefixRules ArithmeticProductComparison ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import ArithmeticQuarterGrowth ArithmeticSourceBottomModels ArithmeticSourceBottomSegment.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticSourcePremiseInduction ArithmeticSourceRootReserve.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticTowerDigitGrowth ArithmeticTowerFixedIteration ArithmeticTowerRowSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticTowerSyntax ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticTypedModelSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationReserve ArithmeticTypedSourceRankedRootReserve ArithmeticTypedSourceTreeViews.
From PTSrk.SelfConsistency Require Import ArithmeticTypedVariable ArithmeticWitnessAssignments ArithmeticWorkerBodyRows ElementaryArithmetic.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax StructuralCodes.
Module ArithmeticTypedSourceCanonicalRoot.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticDomainSyntax.ArithmeticDomainSyntax ArithmeticTowerSyntax.ArithmeticTowerSyntax
 ArithmeticHalvingDeductions.ArithmeticHalvingDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeDeductions.ArithmeticTreeDeductions
 ArithmeticTypedSourceTreeViews.ArithmeticTypedSourceTreeViews ArithmeticCutCubicHeight.ArithmeticCutCubicHeight
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax.

Import ArithmeticWorkerBodyRows.ArithmeticWorkerBodyRows ArithmeticTowerRowSyntax.ArithmeticTowerRowSyntax ArithmeticCutTreeBudget.ArithmeticCutTreeBudget.


Import StructuralCodes ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax.
Import ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.
Import ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticCallBounds.ArithmeticCallBounds ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.
Local Abbreviation full:=ArithmeticTypedSourceRankedRootReserve.full.
Local Abbreviation advance:=ArithmeticTowerFixedIteration.advance.
Local Abbreviation iterate:=ArithmeticTermTowerBounds.iterate.
Definition large W:=iterate 177 W.
Definition cubical G c (C:derives G (Le (numeral 256) c)):derives G (Le (numeral 433) (full c)).
Proof.
 assert (L:derives G (Le (numeral 8) c)) by (eapply transitive;[apply (ArithmeticNumeralDeductions.order 256 8);lia|exact C]).
 eapply transitive;[apply (ArithmeticNumeralDeductions.order 512 433);lia|].
 eapply left_equality;[eapply transitivity;[apply multiplication_right;apply (ArithmeticNumeralDeductions.multiply 8 8)|apply (ArithmeticNumeralDeductions.multiply 8 64)]|].
 apply ArithmeticProductComparison.monotone;[exact L|apply ArithmeticProductComparison.monotone;exact L].
Defined.
Definition paid G w R c j h q (M:derives G (model w R (Succ w))) (F:derives G (fact R (Succ w) Tree [c;j]))
 (H:derives G (ArithmeticHalvingDeductions.half w h)) (Q:derives G (ArithmeticHalvingDeductions.half h q)):
 derives G (And (Le (Add (advance 433 q) (full c)) h) (Le w (Exp q))).
Proof.
 assert (C:derives G (Le (numeral 433) (full c))) by (apply cubical;exact (ArithmeticSourceRootReserve.large _ _ _ _ _ M F)).
 assert (X:derives G (Le (ArithmeticQuarterGrowth.twice (ArithmeticQuarterGrowth.twice (full c))) h)) by
 (apply ArithmeticHalvingOrder.double_cancel;eapply transitive;[exact (ArithmeticTypedSourceRankedRootReserve.eight _ _ _ _ _ M F)|apply ArithmeticHalvingOrder.upper;exact H]).
 assert (Y:derives G (Le (Add (full c) (full c)) q)) by
 (apply ArithmeticHalvingOrder.double_cancel;eapply transitive;[exact X|apply ArithmeticHalvingOrder.upper;exact Q]).
 apply and_intro.
 - eapply left_equality;[apply symmetry,addition_left,ArithmeticTowerFixedIteration.advance_add|].
   eapply left_equality;[apply symmetry,ArithmeticAdditionAssociativity.associative|].
   eapply transitive;[|apply ArithmeticHalvingOrder.lower;exact Q];apply ArithmeticAdditionOrder.right_monotone;eapply transitive;[apply ArithmeticAdditionOrder.left_monotone;exact C|exact Y].
 - eapply and_right;exact (ArithmeticSourceRootReserve.paid _ _ _ _ _ _ _ M F H Q).
Defined.
Definition start (p:nat->term) q:=ArithmeticClauseInvariant.formulas [
 model (p 0) (p 1) (Succ (p 0));fact (p 1) (Succ (p 0)) Tree [p 2;ArithmeticTypedSourceTreeViews.bottom_claim (p 3)];
 ArithmeticTowerSyntax.segment (p 4) (p 5) (p 6) (p 7);Le (Add (advance 433 q) (full (p 2))) (p 4);Le (p 0) (Exp q)].
Lemma start_rename p q f:rename_formula f (start p q)=start (acted f p) (rename_term f q).
Proof. unfold start,ArithmeticTypedSourceRankedRootReserve.full,ArithmeticTypedSourceRankedRootReserve.weight,ArithmeticTypedSourceRankedRootReserve.sq;cbn [ArithmeticClauseInvariant.formulas rename_formula rename_term];rewrite model_rename,fact_rename,ArithmeticTowerRowSyntax.segment_rename,ArithmeticTowerFixedIteration.advance_rename;cbn [map];rewrite ArithmeticTypedSourceTreeViews.claim_rename;reflexivity. Qed.
Definition fields (p:nat->term) q O u y i:=nth i [large (p 0);O;p 2;p 3;p 4;p 5;p 6;p 7;advance 433 q;u;y;large (p 0)] Zero.
Definition point p q O u y:=And (ArithmeticSourceBottomModels.frame (fields p q O u y))
 (And (Le (iterate 177 (p 2)) (large (p 0))) (Le (Add (advance 433 q) (full (p 2))) (p 4))).
Definition cap p:=Add (p 5) (ArithmeticFiniteSetActions.capacity (Succ (large (p 0)))).
Definition bundle p:=ArithmeticBoundedQuantifierBlocks.exists_block 4 (cap p) (point (fun i=>up 4 (p i)) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma point_rename p q O u y f:rename_formula f (point p q O u y)=point (acted f p) (rename_term f q) (rename_term f O) (rename_term f u) (rename_term f y).
Proof. unfold point,ArithmeticSourceBottomModels.frame,fields,large,ArithmeticTypedSourceRankedRootReserve.full,ArithmeticTypedSourceRankedRootReserve.weight,ArithmeticTypedSourceRankedRootReserve.sq;cbn [ArithmeticClauseInvariant.formulas nth rename_formula rename_term].
 rewrite model_rename,fact_rename,ArithmeticTowerRowSyntax.segment_rename,!ArithmeticBoundedDigitSubstitution.bounded_digit_rename,ArithmeticTypedModelSyntax.syntax_limit_rename,ArithmeticTypedModelSyntax.normal_limit_rename;cbn [map rename_term];rewrite ArithmeticTypedSourceTreeViews.claim_rename,!ArithmeticTowerFixedIteration.advance_rename,!ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma point_subst p q O u y f:subst_formula f (point p q O u y)=point (replaced f p) (subst_term f q) (subst_term f O) (subst_term f u) (subst_term f y).
Proof. unfold point,ArithmeticSourceBottomModels.frame,fields,large,ArithmeticTypedSourceRankedRootReserve.full,ArithmeticTypedSourceRankedRootReserve.weight,ArithmeticTypedSourceRankedRootReserve.sq;cbn [ArithmeticClauseInvariant.formulas nth subst_formula subst_term].
 rewrite ArithmeticHornModelSubstitution.original_model_subst,fact_subst,ArithmeticTowerRowSyntax.segment_subst,!ArithmeticBoundedDigitSubstitution.bounded_digit_subst,ArithmeticTypedModelSyntax.syntax_limit_subst,ArithmeticTypedModelSyntax.normal_limit_subst;cbn [map subst_term];unfold ArithmeticTypedSourceTreeViews.bottom_claim,tj;rewrite ArithmeticTypedVariable.unary_subst,!ArithmeticCallSyntax.pair_subst,!ArithmeticTowerFixedIteration.advance_subst,!ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Lemma point_ext p v q O u y (E:forall i,p i=v i):point p q O u y=point v q O u y.
Proof. unfold point,ArithmeticSourceBottomModels.frame,fields;cbn [nth];repeat rewrite E;reflexivity. Qed.
Lemma bundle_rename p f:rename_formula f (bundle p)=bundle (acted f p).
Proof. unfold bundle;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_rename;unfold cap,large;cbn [rename_term];unfold ArithmeticFiniteSetActions.capacity;cbn [rename_term];rewrite ArithmeticTermTowerBounds.iterate_rename;f_equal;apply point_ext;intro i;apply up_rename. Qed.
Local Ltac pull H:=first [exact (and_left _ _ _ H)|let V:=constr:(and_right _ _ _ H) in pull V].
Definition indices G p q (H:derives G (start p q)):derives G (And (Le q (p 4)) (Le (advance 433 q) (p 4))).
Proof. assert (Z:derives G (Le (advance 433 q) (p 4))) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|pull H]).
 apply and_intro;[|exact Z];eapply transitive;[|exact Z];eapply right_equality;[apply symmetry,ArithmeticTowerFixedIteration.advance_add|apply ArithmeticAdditionCancellation.extend_right]. Defined.
Definition assemble G p q x u y O (H:derives G (start p q)) (X:derives G (ArithmeticSourceBottomSegment.observation p q x))
 (U:derives G (ArithmeticSourceBottomSegment.observation p (advance 433 q) u)) (Y:derives G (ArithmeticSourceBottomSegment.observation p (p 4) y))
 (MO:derives G (model (large (p 0)) O (Succ (large (p 0))))) (BO:derives G (Le O (ArithmeticFiniteSetActions.capacity (Succ (large (p 0)))))):
 derives G (bundle p).
Proof.
 pose proof (indices _ _ _ H) as IL.
 assert (SG:derives G (ArithmeticTowerSyntax.segment (p 4) (p 5) (p 6) (p 7))) by (pull H).
 assert (F:derives G (fact (p 1) (Succ (p 0)) Tree [p 2;ArithmeticTypedSourceTreeViews.bottom_claim (p 3)])) by (pull H).
 assert (WX:derives G (Le (p 0) x)) by (eapply transitive;[pull H|exact (ArithmeticWorkerBodyRows.observed _ _ _ _ _ _ _ (ArithmeticTowerDigitGrowth.lower _ _ _ _ _ _ SG (and_left _ _ _ IL)) (and_right _ _ _ X))]).
 pose proof (ArithmeticTowerFixedIteration.repeated 433 _ _ _ _ _ _ _ _ SG (and_right _ _ _ IL) (and_right _ _ _ U) (and_right _ _ _ X)) as EQ.
 assert (BOUND:derives G (Le (iterate 256 (large (p 0))) u)) by
 (eapply right_equality;[apply symmetry;exact EQ|change (derives G (Le (iterate 433 (p 0)) (iterate 433 x)));apply ArithmeticTermTowerBounds.monotone;exact WX]).
 assert (WU:derives G (Le (large (p 0)) u)) by (eapply transitive;[apply ArithmeticTermTowerBounds.increasing|exact BOUND]).
 pose proof (ArithmeticSourceModelWitnesses.carriers G (large (p 0)) (large (p 0)) (reflexive _ _)) as CARR.
 assert (SM:derives G (Le (large (p 0)) (p 5))) by (eapply transitive;[exact WU|eapply and_left;exact U]).
 assert (QM:derives G (Le q (p 5))) by (eapply transitive;[eapply and_left;exact IL|eapply and_left;exact SG]).
 assert (FO:derives G (fact O (Succ (large (p 0))) Tree [p 2;ArithmeticTypedSourceTreeViews.bottom_claim (p 3)])) by
 (eapply ArithmeticModelCarrier.original_fact;[apply ArithmeticTermTowerBounds.increasing|pull H|exact MO|exact F]).
 eapply (ArithmeticWitnessAssignments.witnesses _ 4 _ _ (fun i=>match i with 0=>y|1=>u|2=>O|_=>q end)).
 - intros [|[|[|[|i]]]] K;try lia;unfold cap;first [eapply transitive;[eapply and_left;exact Y|apply ArithmeticAdditionCancellation.extend_right]|eapply transitive;[eapply and_left;exact U|apply ArithmeticAdditionCancellation.extend_right]|eapply transitive;[exact BO|apply ArithmeticDigitBounds.extend_left]|eapply transitive;[exact QM|apply ArithmeticAdditionCancellation.extend_right]].
 - rewrite point_subst;erewrite point_ext;[|intro i;apply assign_up]. apply and_intro.
   + unfold ArithmeticSourceBottomModels.frame,fields;cbn [nth ArithmeticClauseInvariant.formulas].
     repeat (apply and_intro;[first [exact MO|exact FO|exact SG|exact WU|exact SM|apply reflexive|eapply and_right;exact U|eapply and_right;exact Y|eapply and_left;exact U|eapply and_left;exact Y|
       eapply transitive;[apply ArithmeticAdditionOrder.right_monotone,ArithmeticTypedSourceApplicationReserve.grows|pull H]|
       eapply transitive;[eapply and_left;exact CARR|exact BOUND]|eapply transitive;[eapply and_right;exact CARR|exact BOUND]]|]);apply eq_reflexivity.
   + apply and_intro;[apply ArithmeticTermTowerBounds.monotone;apply reflects;exact (field_bound _ _ _ _ _ 0 F)|pull H].
Defined.
Definition fresh_checker G p q x u y (H:derives G (start p q)) (X:derives G (ArithmeticSourceBottomSegment.observation p q x))
 (U:derives G (ArithmeticSourceBottomSegment.observation p (advance 433 q) u)) (Y:derives G (ArithmeticSourceBottomSegment.observation p (p 4) y)):derives G (bundle p).
Proof.
 pose proof (renaming _ _ S H) as HH;rewrite start_rename in HH. pose proof (renaming _ _ S X) as XX;rewrite ArithmeticSourceBottomSegment.observation_rename in XX.
 pose proof (renaming _ _ S U) as UU;rewrite ArithmeticSourceBottomSegment.observation_rename,ArithmeticTowerFixedIteration.advance_rename in UU.
 pose proof (renaming _ _ S Y) as YY;rewrite ArithmeticSourceBottomSegment.observation_rename in YY.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (large (p 0)) (Succ (large (p 0))))|].
 unfold shift_formula;rewrite bundle_rename;eapply assemble;[apply under;exact HH|apply under;exact XX|apply under;exact UU|apply under;exact YY| |].
 - unfold large,acted;rewrite <-ArithmeticTermTowerBounds.iterate_rename;eapply and_right;apply here.
 - unfold large,acted;rewrite <-ArithmeticTermTowerBounds.iterate_rename;eapply and_left;apply here.
Defined.
Definition observe G p q i B (H:derives G (start p q)) (L:derives G (Le i (p 4)))
 (C:forall J f x,ArithmeticSourceModelWitnesses.extends G J f->derives J (ArithmeticSourceBottomSegment.observation (acted f p) (rename_term f i) x)->derives J (rename_formula f B)):derives G B.
Proof. eapply (ArithmeticSourceModelWitnesses.with_digit G (p 4) (p 5) (p 6) (p 7) i B);[pull H|exact L|].
 intros J f x m V D;apply (C J f x m);apply and_intro;assumption. Defined.
Definition finish G p q x u (H:derives G (start p q)) (X:derives G (ArithmeticSourceBottomSegment.observation p q x))
 (U:derives G (ArithmeticSourceBottomSegment.observation p (advance 433 q) u)):derives G (bundle p).
Proof. eapply (observe G p q (p 4));[exact H|apply reflexive|]. intros J f y m Y;rewrite bundle_rename.
 pose proof (m _ H) as HH;rewrite start_rename in HH. pose proof (m _ X) as XX;rewrite ArithmeticSourceBottomSegment.observation_rename in XX.
 pose proof (m _ U) as UU;rewrite ArithmeticSourceBottomSegment.observation_rename,ArithmeticTowerFixedIteration.advance_rename in UU.
 exact (fresh_checker _ _ _ _ _ _ HH XX UU Y). Defined.
Definition middle G p q x (H:derives G (start p q)) (X:derives G (ArithmeticSourceBottomSegment.observation p q x)):derives G (bundle p).
Proof. eapply (observe G p q (advance 433 q));[exact H|eapply and_right;exact (indices _ _ _ H)|]. intros J f u m U;rewrite bundle_rename.
 pose proof (m _ H) as HH;rewrite start_rename in HH. pose proof (m _ X) as XX;rewrite ArithmeticSourceBottomSegment.observation_rename in XX.
 rewrite ArithmeticTowerFixedIteration.advance_rename in U;exact (finish _ _ _ _ _ HH XX U). Defined.
Definition at_start G p q (H:derives G (start p q)):derives G (bundle p).
Proof. eapply (observe G p q q);[exact H|eapply and_left;exact (indices _ _ _ H)|]. intros J f x m X;rewrite bundle_rename.
 pose proof (m _ H) as HH;rewrite start_rename in HH;exact (middle _ _ _ _ HH X). Defined.
Theorem from_segment G (p:nat->term) (M:derives G (model (p 0) (p 1) (Succ (p 0)))) (F:derives G (fact (p 1) (Succ (p 0)) Tree [p 2;ArithmeticTypedSourceTreeViews.bottom_claim (p 3)]))
 (SG:derives G (ArithmeticTowerSyntax.segment (p 4) (p 5) (p 6) (p 7))) (HF:derives G (ArithmeticHalvingDeductions.half (p 0) (p 4))):derives G (bundle p).
Proof.
 pose proof (renaming _ _ S M) as MM;rewrite model_rename in MM. pose proof (renaming _ _ S F) as FF;rewrite fact_rename in FF;cbn [map] in FF;rewrite ArithmeticTypedSourceTreeViews.claim_rename in FF.
 pose proof (renaming _ _ S SG) as SS;rewrite ArithmeticTowerRowSyntax.segment_rename in SS;pose proof (renaming _ _ S HF) as HH.
 eapply ex_elim;[exact (all_elim G _ (p 4) (closed G _ ArithmeticHalvingDeductions.total_all))|];unfold shift_formula;rewrite bundle_rename.
 match goal with |-derives ?J _=>assert (K:derives J (And (Le (Add (advance 433 (Var 0)) (full (rename_term S (p 2)))) (rename_term S (p 4))) (Le (rename_term S (p 0)) (Exp (Var 0))))) by
 (eapply paid;[apply under;exact MM|apply under;exact FF|apply under;exact HH|eapply and_right;apply here]) end.
 eapply (at_start _ _ (Var 0));unfold start;repeat (apply and_intro;[first [apply under;exact MM|apply under;exact FF|apply under;exact SS|eapply and_left;exact K|eapply and_right;exact K]|]);apply eq_reflexivity.
Qed.
End ArithmeticTypedSourceCanonicalRoot.
Print Assumptions ArithmeticTypedSourceCanonicalRoot.from_segment.
