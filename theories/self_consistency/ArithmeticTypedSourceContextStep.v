(** Invert an original well-formed context proof at extension. Both the
    sorted declaration and the predecessor context have genuine smaller proofs. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceContextOrigin ArithmeticTypedSourceGradeOrigins.
Module ArithmeticTypedSourceContextStep.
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
Definition point W R c z C A x y g n v:=And (Le (Succ x) c) (And (Le (Succ g) c)
 (And (fact R (Succ W) Natural [y;n]) (And (fact R (Succ W) Natural [z;Succ n]) (And (fact R (Succ W) Natural [g;v])
 (And (fact R (Succ W) Tree [x;tj y C A (sort g)]) (ArithmeticTypedSourceContextOrigin.found W R x y C)))))).
Definition entry W R c z C A:=ArithmeticBoundedQuantifierBlocks.exists_block 5 W (point (up 5 W) (up 5 R) (up 5 c) (up 5 z) (up 5 C) (up 5 A) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma found_subst W R c z C s:subst_formula s (ArithmeticTypedSourceContextOrigin.found W R c z C)=ArithmeticTypedSourceContextOrigin.found (subst_term s W) (subst_term s R) (subst_term s c) (subst_term s z) (subst_term s C).
Proof. unfold ArithmeticTypedSourceContextOrigin.found,BEx;cbn [subst_formula];rewrite fact_subst;cbn [map subst_term];rewrite ArithmeticTypedSourceContextOrigin.form_subst,!ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma point_subst W R c z C A x y g n v s:subst_formula s (point W R c z C A x y g n v)=point (subst_term s W) (subst_term s R) (subst_term s c)
 (subst_term s z) (subst_term s C) (subst_term s A) (subst_term s x) (subst_term s y) (subst_term s g) (subst_term s n) (subst_term s v).
Proof. unfold point;cbn [subst_formula subst_term];rewrite !fact_subst,found_subst;reflexivity. Qed.
Lemma point_rename W R c z C A x y g n v f:rename_formula f (point W R c z C A x y g n v)=point (rename_term f W) (rename_term f R) (rename_term f c)
 (rename_term f z) (rename_term f C) (rename_term f A) (rename_term f x) (rename_term f y) (rename_term f g) (rename_term f n) (rename_term f v).
Proof. unfold point;cbn [rename_formula rename_term];rewrite !fact_rename,ArithmeticTypedSourceContextOrigin.found_rename;cbn [map rename_term];rewrite ArithmeticTypedSourceTreeViews.tj_rename;unfold sort;rewrite ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma entry_subst W R c z C A s:subst_formula s (entry W R c z C A)=entry (subst_term s W) (subst_term s R) (subst_term s c) (subst_term s z) (subst_term s C) (subst_term s A).
Proof. unfold entry;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,!lifted_up;reflexivity. Qed.
Lemma entry_rename W R c z C A f:rename_formula f (entry W R c z C A)=entry (rename_term f W) (rename_term f R) (rename_term f c) (rename_term f z) (rename_term f C) (rename_term f A).
Proof. unfold entry;rewrite block_rename,point_rename,!up_rename;reflexivity. Qed.
Definition template:=Imp (Eq (Var 0) (cj (Var 4) (ext (Var 5) (Var 6)))) (entry (Var 2) (Var 3) (Var 1) (Var 4) (Var 5) (Var 6)).
Lemma exact_template e c j:result template e c j=Imp (Eq j (cj (e 2) (ext (e 3) (e 4)))) (entry (e 0) (e 1) c (e 2) (e 3) (e 4)).
Proof. unfold result,template;cbn [subst_formula];rewrite entry_subst;reflexivity. Qed.
Lemma bounded_template:bounded template.
Proof. apply bounded_imp;[constructor|apply exists_bounded];unfold point,ArithmeticTypedSourceContextOrigin.found;repeat first [apply fact_bounded|apply bounded_le|apply bounded_and|apply bounded_ex].
Qed.
Definition pack G W R c z C A x y g n v (M:derives G (model W R (Succ W)))
 (X:derives G (Le (Succ x) c)) (Y:derives G (Le (Succ g) c)) (N:derives G (fact R (Succ W) Natural [y;n]))
 (NZ:derives G (fact R (Succ W) Natural [z;Succ n])) (NG:derives G (fact R (Succ W) Natural [g;v]))
 (S0:derives G (fact R (Succ W) Tree [x;tj y C A (sort g)])):derives G (entry W R c z C A).
Proof. eapply (ArithmeticWitnessAssignments.witnesses _ 5 _ _ (fun i=>match i with 0=>v|1=>n|2=>g|3=>y|_=>x end)).
 - intros [|[|[|[|[|i]]]]] K;try lia;apply reflects;first [exact (field_bound _ _ _ _ _ 1 NG)|exact (field_bound _ _ _ _ _ 1 N)|exact (field_bound _ _ _ _ _ 0 NG)|exact (field_bound _ _ _ _ _ 0 N)|exact (field_bound _ _ _ _ _ 0 S0)].
 - rewrite point_subst,!assign_up;cbn [subst_term];do 6 (apply and_intro;[assumption|]).
   exact (ArithmeticTypedSourceContextOrigin.present G W R x ArithmeticTypedSourceContextOrigin.type_case y C (pair_term A (sort g)) M S0).
Defined.
Definition enter G (e:fs) c cs z C A zn y g n v (M:ArithmeticSourceTreeInduction.certificate G e)
 (E:derives G (Eq (pair_term (cj zn (ext C A)) (pair_term (pair_term (nc 1) (codes [y;C;A;g])) cs)) c))
 (MATCH:derives G (Eq (cj zn (ext C A)) (cj z (ext (e 3) (e 4)))))
 (N:derives G (fact (e 1) (Succ (e 0)) Natural [y;n])) (NN:derives G (fact (e 1) (Succ (e 0)) Natural [zn;Succ n]))
 (NG:derives G (fact (e 1) (Succ (e 0)) Natural [g;v]))
 (K:derives G (child template e cs (tj y C A (sort g)))):derives G (entry (e 0) (e 1) c z (e 3) (e 4)).
Proof.
 pose proof (ArithmeticTreeDeductions.unary_injective _ _ _ _ MATCH) as P.
 pose proof (ArithmeticPairDeductions.first _ _ _ _ _ P) as Z;pose proof (ArithmeticPairDeductions.second _ _ _ _ _ P) as F.
 pose proof (ArithmeticTreeDeductions.unary_injective _ _ _ _ F) as PX;pose proof (ArithmeticPairDeductions.first _ _ _ _ _ PX) as CZ;pose proof (ArithmeticPairDeductions.second _ _ _ _ _ PX) as AZ.
 assert (GR:derives G (Le (Succ g) c)).
 { eapply right_equality;[exact E|]. eapply transitive;[|apply forget_successor,ArithmeticPairDeductions.right_bound]. eapply transitive;[|apply forget_successor,ArithmeticPairDeductions.left_bound].
   eapply transitive;[exact (ArithmeticTypedSourceGradeOrigins.code_field [y;C;A;g] 3 G ltac:(cbn;lia))|apply forget_successor,ArithmeticPairDeductions.right_bound]. }
 pose proof (ArithmeticSourceTreeInduction.children_below _ _ _ _ _ E) as CC.
 pose proof (renaming _ _ S GR) as GG;pose proof (renaming _ _ S CC) as SC;pose proof (renaming _ _ S M) as MM;rewrite model_rename in MM.
 pose proof (renaming _ _ S N) as NR;rewrite fact_rename in NR;pose proof (renaming _ _ S NG) as GRN;rewrite fact_rename in GRN.
 assert (N0:derives G (fact (e 1) (Succ (e 0)) Natural [z;Succ n])) by (eapply two_equal;[exact Z|apply eq_reflexivity|exact NN]).
 pose proof (renaming _ _ S N0) as R0;rewrite fact_rename in R0.
 pose proof (renaming _ _ S CZ) as C0;pose proof (renaming _ _ S AZ) as A0.
 eapply ex_elim;[exact K|];unfold shift_formula;rewrite entry_rename.
 match goal with |-derives (?F::?G) _=>pose proof (here G F) as V end.
 eapply pack;[apply under;exact MM|eapply transitive;[eapply and_left;eapply and_right;exact V|apply under;exact SC]|apply under;exact GG|apply under;exact NR|apply under;exact R0|apply under;exact GRN|].
 eapply two_equal;[apply eq_reflexivity| |eapply and_left;do 2 eapply and_right;exact V].
 unfold shift_term;rewrite ArithmeticTypedSourceTreeViews.tj_rename;unfold sort;rewrite ArithmeticArgumentPruning.unary_rename.
 apply ArithmeticTypedSourceApplicationRules.tj_equal;[apply eq_reflexivity|apply under;exact C0|apply under;exact A0|apply eq_reflexivity].
Defined.
Local Ltac reject tag:=
 let e:=fresh "e" in let K:=fresh "K" in
 intros ? e ? ? _ _ _ _ _ _ _ _;rewrite exact_template;apply imp_intro,false_elim;
 eapply (ArithmeticTreeDeductions.unary_distinct _ tag GEmpty);[discriminate|apply here].
Definition cases:ArithmeticSourceTreeInduction.rule_cases template (Eq Zero Zero).
Proof.
 unfold ArithmeticSourceTreeInduction.rule_cases;cbn [ArithmeticCheckerRules.rules ArithmeticSourceTreeInduction.cases_for].
 split;[|].
 - intros G e c cs _ _ _ _ _ _ _ _;rewrite exact_template;apply imp_intro,false_elim.
   eapply (ArithmeticTreeDeductions.pair_small _ _ _ (tag_number GEmpty));[cbn;lia|].
   apply symmetry;eapply ArithmeticPairDeductions.second;eapply ArithmeticTreeDeductions.unary_injective;apply here.
 - split;[|].
   + intros G e c cs _ M EC J CH T P K;rewrite exact_template;apply imp_intro.
     eapply (enter _ e c cs (e 2) (Var 1) (Var 4) (Var 3) (Var 0) (Var 5) (Var 2) (Var 6)).
     * apply under;exact M.
     * apply under;exact EC.
     * apply here.
     * apply under;eapply (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_extend Natural [Var 0;Var 2] 0);[cbn;lia|reflexivity|exact P].
     * apply under;eapply (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_extend Natural [Var 3;Succ (Var 2)] 4);[cbn;lia|reflexivity|exact P].
     * apply under;eapply (ArithmeticSourceLeafRules.source_fact G e ArithmeticCheckerRules.rule_extend Natural [Var 5;Var 6] 3);[cbn;lia|reflexivity|exact P].
     * apply under;eapply and_left;exact K.
   + do 6 (split;[reject CVar|]);do 8 (split;[reject ERefl|]);exact tt.
Defined.
Theorem extension G W R c z C A (M:derives G (model W R (Succ W))) (F:derives G (fact R (Succ W) Tree [c;cj z (ext C A)])):derives G (entry W R c z C A).
Proof. pose (e:=fun i=>match i with 0=>W|1=>R|2=>z|3=>C|_=>A end).
 pose proof (ArithmeticSourceTreeInduction.tree G template (Eq Zero Zero) e c (cj z (ext C A)) bounded_template cases (eq_reflexivity G Zero) M F) as T.
 rewrite exact_template in T;exact (imp_elim _ _ _ T (eq_reflexivity _ _)).
Qed.
End ArithmeticTypedSourceContextStep.
Print Assumptions ArithmeticTypedSourceContextStep.extension.
