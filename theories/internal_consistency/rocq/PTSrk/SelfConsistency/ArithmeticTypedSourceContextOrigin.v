(** Every accepted original judgment carries a no-larger original proof
    of well-formedness for its exact source context. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticHornModelSubstitution ArithmeticFiniteSetActions ArithmeticFormulaScopes ArithmeticFiniteComprehension ArithmeticTreeDeductions ArithmeticCheckerRules ArithmeticCallCongruence ArithmeticFiniteLeastRelation ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticTraceFiniteModel ArithmeticTraceInputBounds ArithmeticCheckerArithmetization ArithmeticOriginalModelExistence ArithmeticProfileConstruction ArithmeticTerminalWorkerProfile ArithmeticPartialWorkerProfile.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticReadbackFunctionality ArithmeticNormalReadIdentity ArithmeticNormalizedConstruction ArithmeticDigitSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourcePackets ArithmeticTypedSourceImages.
From PTSrk.SelfConsistency Require Import ArithmeticSourceEqualityPackets ArithmeticSourcePremiseInduction ArithmeticTypedSourceImagePrefix ArithmeticTypedModelSyntax ArithmeticTypedLiftModelActions ArithmeticTowerRowSyntax ArithmeticTowerSyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules.
From PTSrk.SelfConsistency Require Import ArithmeticSourcePacketWindow ArithmeticAdditionOrder.
From PTSrk.SelfConsistency Require Import ArithmeticWorkerBodyEnvironment ArithmeticWorkerBodyRows ArithmeticTermTowerBounds ArithmeticTowerFixedIteration ArithmeticTypedSourceTransfer ArithmeticTowerRowSyntax ArithmeticNumeralDeductions ArithmeticProductComparison.
From PTSrk.SelfConsistency Require Import ArithmeticSourceWindowBudget ArithmeticSourcePacketAccess ArithmeticTypedSourceLeafPackets ArithmeticTypedSourceImageBinders ArithmeticTypedSourceImageContext ArithmeticNormalizedProgram.
From PTSrk.SelfConsistency Require Import ArithmeticSourceLeafBudget ArithmeticNaturalHeadRecovery ArithmeticNaturalFunctionality.
From PTSrk.SelfConsistency Require Import ArithmeticSourceWindowLeaves ArithmeticSourceStructuralRules ArithmeticSourcePacketIntroduction ArithmeticSourceTreeInduction ArithmeticHornInstanceSyntax ArithmeticClauseInvariant.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticBottomReadback ArithmeticSourceJudgmentFields ArithmeticSourceRootReserve.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBottomObservation ArithmeticSourceModelWitnesses ArithmeticTypedSourceTreeViews.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBottomModels ArithmeticSourceModelWitnesses ArithmeticTypedSourceLambda.
From PTSrk.SelfConsistency Require Import ArithmeticSourceLocations ArithmeticSourceBinderSchedule.
From PTSrk.SelfConsistency Require Import ArithmeticSourceStageConstruction ArithmeticAdditionAssociativity ArithmeticDomainSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticSourceStageSelection ArithmeticGroundHornSyntax ArithmeticTypedSourceLambda.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationReserve ArithmeticTypedSourceApplicationDispatch ArithmeticTypedSourceApplicationCases
 ArithmeticTypedSourceSuppliedApplication ArithmeticTypedSourceWorkerTransfer ArithmeticTypedSourceImageContext
 ArithmeticSourceCommonImages ArithmeticTypedSingleSetup ArithmeticSourceLeafRules ArithmeticSourceStructuralRules.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceFunctionHeads ArithmeticTypedLiftSetup ArithmeticTypedSourceBinderPackets.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceGradeOrigins ArithmeticTypingFunctionality ArithmeticNumericFiniteModel ArithmeticTypedSourceSuppliedBeta ArithmeticRigidReadback.
From PTSrk.SelfConsistency Require Import ArithmeticTypedVariable.
Module ArithmeticTypedSourceContextOrigin.
Import ArithmeticTypedSourceBinderPackets.ArithmeticTypedSourceBinderPackets.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.

Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticScopeClauseViews.ArithmeticScopeClauseViews ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.

Import StructuralCodes ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticTreeCodes.ArithmeticTreeCodes.
Import ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Import ArithmeticTypedSourcePackets.ArithmeticTypedSourcePackets ArithmeticTypedSourceImages.ArithmeticTypedSourceImages.
Import ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.

Local Abbreviation fs:=(nat->term).
Inductive kind:=wf_case|type_case|equal_case.
Definition form k z C v:=match k with wf_case=>cj z C|type_case=>unary CVar (pair_term z (pair_term C v))|equal_case=>unary ERefl (pair_term z (pair_term C v)) end.
Lemma form_rename k z C v f:rename_term f (form k z C v)=form k (rename_term f z) (rename_term f C) (rename_term f v).
Proof. destruct k;unfold form,cj;rewrite ArithmeticArgumentPruning.unary_rename,!pair_rename;reflexivity. Qed.
Lemma form_subst k z C v f:subst_term f (form k z C v)=form k (subst_term f z) (subst_term f C) (subst_term f v).
Proof. destruct k;unfold form,cj;rewrite ArithmeticTypedVariable.unary_subst,!ArithmeticCallSyntax.pair_subst;reflexivity. Qed.
Definition possible j z C v:=Or (Eq j (form wf_case z C v)) (Or (Eq j (form type_case z C v)) (Eq j (form equal_case z C v))).
Definition point W R c j y z C v:=And (Le y c) (And (fact R (Succ W) Tree [y;form wf_case z C v]) (possible j z C v)).
Lemma point_rename W R c j y z C v f:rename_formula f (point W R c j y z C v)=point (rename_term f W) (rename_term f R) (rename_term f c) (rename_term f j) (rename_term f y) (rename_term f z) (rename_term f C) (rename_term f v).
Proof. unfold point,possible;cbn [rename_formula];rewrite fact_rename;cbn [map rename_term];rewrite !form_rename;reflexivity. Qed.
Lemma point_subst W R c j y z C v f:subst_formula f (point W R c j y z C v)=point (subst_term f W) (subst_term f R) (subst_term f c) (subst_term f j) (subst_term f y) (subst_term f z) (subst_term f C) (subst_term f v).
Proof. unfold point,possible;cbn [subst_formula];rewrite fact_subst;cbn [map subst_term];rewrite !form_subst;reflexivity. Qed.
Definition bundle W R c j:=ArithmeticBoundedQuantifierBlocks.exists_block 4 W (point (up 4 W) (up 4 R) (up 4 c) (up 4 j) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma bundle_rename W R c j f:rename_formula f (bundle W R c j)=bundle (rename_term f W) (rename_term f R) (rename_term f c) (rename_term f j).
Proof. unfold bundle;rewrite block_rename,point_rename,!up_rename;reflexivity. Qed.
Lemma bundle_subst W R c j f:subst_formula f (bundle W R c j)=bundle (subst_term f W) (subst_term f R) (subst_term f c) (subst_term f j).
Proof. unfold bundle;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,!lifted_up;reflexivity. Qed.
Definition template:=bundle (Var 2) (Var 3) (Var 1) (Var 0).
Lemma exact_template e c j:result template e c j=bundle (e 0) (e 1) c j.
Proof. unfold result,template;rewrite bundle_subst;reflexivity. Qed.
Lemma bounded_template:bounded template.
Proof. apply exists_bounded;unfold point,possible;repeat first [apply bounded_and|apply bounded_or|apply fact_bounded|constructor]. Qed.
Definition context_of G k l z C v z' C' v' (E:derives G (Eq (form k z C v) (form l z' C' v'))):derives G (And (Eq z z') (Eq C C')).
Proof. destruct k,l;cbn [form] in E;unfold cj in E.
 all:try (lazymatch type of E with derives _ (Eq (unary ?t _) (unary ?u _))=>apply false_elim;eapply (ArithmeticTreeDeductions.unary_distinct _ t u);[discriminate|exact E] end).
 all:apply ArithmeticTreeDeductions.unary_injective in E;apply and_intro;[eapply ArithmeticPairDeductions.first;exact E|].
 all:first [eapply ArithmeticPairDeductions.second;exact E|eapply ArithmeticPairDeductions.first;eapply ArithmeticPairDeductions.second;exact E].
Defined.
Definition recover G k z C v z' C' v' (H:derives G (possible (form k z C v) z' C' v')):derives G (And (Eq z z') (Eq C C')).
Proof. eapply or_elim;[exact H|eapply (context_of _ k wf_case);apply here|];eapply or_elim;[apply here|eapply (context_of _ k type_case);apply here|eapply (context_of _ k equal_case);apply here]. Defined.
Definition found W R c z C:=BEx c (fact (shift_term R) (Succ (shift_term W)) Tree [Var 0;form wf_case (shift_term z) (shift_term C) Zero]).
Lemma found_rename W R c z C f:rename_formula f (found W R c z C)=found (rename_term f W) (rename_term f R) (rename_term f c) (rename_term f z) (rename_term f C).
Proof. unfold found,BEx;cbn [rename_formula];rewrite fact_rename;cbn [map rename_term];rewrite form_rename,!rename_shift;reflexivity. Qed.
Definition witness G W R c z C y (L:derives G (Le y c)) (F:derives G (fact R (Succ W) Tree [y;cj z C])):derives G (found W R c z C).
Proof. apply (ex_intro _ _ y);unfold inst;cbn [subst_formula subst_term replace_zero];rewrite fact_subst;cbn [map subst_term replace_zero];rewrite form_subst,!instantiate_shift_term;apply and_intro;assumption. Defined.
Definition unpack G W R c k z C v (H:derives G (bundle W R c (form k z C v))):derives G (found W R c z C).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];unfold raise;rewrite found_rename.
 match goal with |-derives ?J _=>assert (PT:derives J (point (up 4 W) (up 4 R) (up 4 c) (form k (up 4 z) (up 4 C) (up 4 v)) (Var 3) (Var 2) (Var 1) (Var 0))) end.
 { unfold up;rewrite <-form_rename;apply here. }
 pose proof (recover _ _ _ _ _ _ _ _ (and_right _ _ _ (and_right _ _ _ PT))) as E.
 eapply witness;[eapply and_left;exact PT|].
 eapply two_equal;[apply eq_reflexivity|unfold cj;apply pair_equal;[apply eq_reflexivity|apply pair_equal;apply symmetry;first [eapply and_left;exact E|eapply and_right;exact E]]|eapply and_left;eapply and_right;exact PT].
Defined.
Definition below G k z C v:derives G (And (Le z (form k z C v)) (And (Le C (form k z C v)) (Le (match k with wf_case=>Zero|_=>v end) (form k z C v)))).
Proof. destruct k;cbn [form cj unary];repeat apply and_intro;try apply zero;
 repeat first [apply forget_successor,ArithmeticPairDeductions.left_bound|apply forget_successor,ArithmeticPairDeductions.right_bound|
   eapply transitive;[|apply forget_successor,ArithmeticPairDeductions.right_bound]].
Defined.
Definition pack G W R c k z C v y (J:derives G (fact R (Succ W) Tree [c;form k z C v]))
 (L:derives G (Le y c)) (H:derives G (fact R (Succ W) Tree [y;cj z C])) : derives G (bundle W R c (form k z C v)).
Proof.
 pose (r:=match k with wf_case=>Zero|_=>v end);pose proof (below G k z C v) as B.
 pose proof (reflects G _ _ (field_bound _ _ _ _ _ 1 J)) as BJ.
 eapply (ArithmeticWitnessAssignments.witnesses _ 4 _ _ (fun i=>match i with 0=>r|1=>C|2=>z|_=>y end)).
 - intros [|[|[|[|i]]]] K;try lia;try (eapply transitive;[|exact BJ];first [exact (and_left _ _ _ B)|exact (and_right _ _ _ (and_right _ _ _ B))|exact (and_left _ _ _ (and_right _ _ _ B))]).
   apply reflects;exact (field_bound _ _ _ _ _ 0 H).
 - rewrite point_subst,!assign_up;cbn [subst_term];apply and_intro;[exact L|apply and_intro;[exact H|]].
   destruct k;[apply or_left|apply or_right,or_left|apply or_right,or_right];apply eq_reflexivity.
Defined.
Definition with_found G W R c z C B (F:derives G (found W R c z C))
 (K:forall J f y,ArithmeticSourceModelWitnesses.extends G J f->derives J (Le y (rename_term f c))->
 derives J (fact (rename_term f R) (Succ (rename_term f W)) Tree [y;cj (rename_term f z) (rename_term f C)])->derives J (rename_formula f B)):derives G B.
Proof. eapply ex_elim;[exact F|];eapply (K _ S (Var 0));[apply ArithmeticSourceModelWitnesses.under_binder|eapply and_left;apply here|eapply and_right;apply here]. Defined.
Definition unpack_shift G e y l z C w (H:derives G (result template (acted S e) y (shift_term (form l z C w)))) : derives G (found (shift_term (e 0)) (shift_term (e 1)) y (shift_term z) (shift_term C)).
Proof. rewrite exact_template in H;unfold shift_term in H;rewrite form_rename in H;eapply unpack;exact H. Defined.
Definition forward G (e:fs) c d k l z C v w (J:derives G (source e c (form k z C v)))
 (B:derives G (Le d c)) (K:derives G (child template e d (form l z C w))):derives G (bundle (e 0) (e 1) c (form k z C v)).
Proof.
 pose proof (renaming _ _ S J) as JJ;rewrite source_rename,form_rename in JJ.
 pose proof (renaming _ _ S B) as BB.
 eapply ex_elim;[exact K|];unfold shift_formula;rewrite bundle_rename,form_rename.
 match goal with |-derives (?A::?G) _=>pose proof (here G A) as F end.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ F))) as I.
 pose proof (unpack_shift _ e (Var 0) l z C w I) as O.
 assert (BC:derives _ (Le (Var 0) (shift_term c))) by (eapply transitive;[eapply and_left;exact F|apply under;exact BB]).
 apply (with_found _ _ _ _ _ _ _ O);intros K0 rho y move YL TY;rewrite bundle_rename,form_rename.
 pose proof (move _ (under _ _ _ JJ)) as JO;rewrite source_rename,form_rename in JO.
 eapply pack;[exact JO|eapply transitive;[exact YL|exact (move _ BC)]|exact TY].
Defined.
Local Ltac local_case :=
 intros G e c cs AM M E J CH T P K;rewrite exact_template.
Local Ltac own_context z C :=
 local_case;match goal with J:derives ?G (source ?e ?c _) |- _ =>
 eapply (pack G (e 0) (e 1) c wf_case z C Zero c);[exact J|apply reflexive|exact J] end.
Local Ltac via_child k l :=
 let G:=fresh "G" in let e:=fresh "e" in let c:=fresh "c" in let cs:=fresh "cs" in let E:=fresh "E" in let J:=fresh "J" in let K:=fresh "K" in
 intros G e c cs _ _ E J _ _ _ K;rewrite exact_template;
 let p:=lazymatch l with wf_case=>constr:(Zero)|_=>open_constr:(_) end in
 eapply (forward G e c cs k l (Var 0) (Var 1) _ p);[exact J|eapply ArithmeticSourceTreeInduction.children_below;exact E|eapply and_left;exact K].
Definition cases:ArithmeticSourceTreeInduction.rule_cases template (Eq Zero Zero).
Proof.
 unfold ArithmeticSourceTreeInduction.rule_cases;cbn [ArithmeticCheckerRules.rules ArithmeticSourceTreeInduction.cases_for].
 split;[own_context (nc 0) (atom GEmpty)|].
 split;[own_context (Var 3) (ext (Var 1) (Var 4))|].
 do 2 (split;[via_child type_case wf_case|]).
 do 4 (split;[via_child type_case type_case|]).
 split;[via_child equal_case type_case|].
 do 2 (split;[via_child equal_case equal_case|]).
 split;[via_child equal_case type_case|].
 do 4 (split;[via_child equal_case equal_case|]);exact tt.
Defined.
Theorem present G W R c k z C v (M:derives G (model W R (Succ W))) (J:derives G (fact R (Succ W) Tree [c;form k z C v])):derives G (found W R c z C).
Proof. pose (e:=fun i=>match i with 0=>W|_=>R end);eapply unpack.
 pose proof (ArithmeticSourceTreeInduction.tree G template (Eq Zero Zero) e c (form k z C v) bounded_template cases (eq_reflexivity G Zero) M J) as H;rewrite exact_template in H;exact H. Qed.
End ArithmeticTypedSourceContextOrigin.
Print Assumptions ArithmeticTypedSourceContextOrigin.present.
