(** Complete the reduction/readback side of dependent substitution. The
    reordered original Substitute endpoint, its scope and its ReadN witness
    are constructed. Only the input contractum's readback and explicit tower
    resources are supplied; no reordered hereditary success is assumed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticDigitSubstitution ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticNormalizedFacts ArithmeticCallBounds ArithmeticCallSyntax ArithmeticStructuralCallBounds
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticReadbackScopeSyntax ArithmeticReadbackScopes ArithmeticNormalCarrier ArithmeticReadbackNormalTransport
 ArithmeticStandardProgram ArithmeticStandardBounds ArithmeticStandardChainSyntax ArithmeticStandardChainTransport
 ArithmeticReadbackStandardParameters ArithmeticReadbackStandardModelSyntax ArithmeticReadbackStandardModels
 ArithmeticReadbackStandardOutput ArithmeticReadbackStandardSyntax ArithmeticReadbackCostProgram.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackCommonChain
 ArithmeticAdditionOrder ArithmeticProductComparison ArithmeticFixedTowerReserve
 ArithmeticForwardReservoir ArithmeticForwardTransitionBounds ArithmeticTowerSyntax ArithmeticTowerRowSyntax
 ArithmeticHistoryStandardBounds ArithmeticHistoryStandardStart ArithmeticForwardState ArithmeticForwardIterationSyntax
 ArithmeticConstructedForwardReadback ArithmeticConstructedStandardReadbackSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackForwardAdapter
 ArithmeticReadbackSubstitutionTransport ArithmeticConstructedSubstitutionSyntax
 ArithmeticCountedModelBounds ArithmeticModelTelescope ArithmeticModelCarrier ArithmeticStandardSubstitutionBudget
 ArithmeticSubstitutionFunctionality ArithmeticSubstitutionScope ArithmeticScopeCarrier.
Module ArithmeticSubstitutionReadbackSquare.

Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments.
Definition capacities W Z:=And (Le W (ArithmeticCountedModelBounds.sub W))
 (And (Le (ArithmeticScopeCarrier.scope_limit (ArithmeticCountedModelBounds.sub W)) Z)
 (ArithmeticStandardChainSyntax.covers Z (ArithmeticCountedModelBounds.common W)
 (ArithmeticCountedModelBounds.normal W) (ArithmeticCountedModelBounds.path W)
 (ArithmeticCountedModelBounds.standard W))).
Lemma capacities_rename W Z rho : rename_formula rho (capacities W Z)=capacities (rename_term rho W) (rename_term rho Z).
Proof. unfold capacities;cbn [rename_formula];rewrite ArithmeticCountedModelBounds.sub_rename,
 ArithmeticScopeCarrier.scope_limit_rename,ArithmeticCountedModelBounds.sub_rename,
 ArithmeticStandardChainSyntax.covers_rename,ArithmeticCountedModelBounds.common_rename,
 ArithmeticCountedModelBounds.normal_rename,ArithmeticCountedModelBounds.path_rename,
 ArithmeticCountedModelBounds.standard_rename;reflexivity. Qed.
Definition inputs W R Z P Q K S n t v u z x c y h M b T k r g U d V p w:=And (model W R (Succ W)) (And (fact R (Succ W) Scope [Succ n;v]) (And (fact R (Succ W) Scope [n;z]) (And (ArithmeticStandardChainSyntax.common Z P Q K S) (And (ArithmeticReadbackCommonChain.result Z P Q S n x c y) (And (fact P (Succ Z) Substitute [Zero;u;t;x]) (And (capacities W Z) (And (ArithmeticTowerSyntax.segment h M b T) (And (ArithmeticTowerSyntax.segment g U d V) (And (ArithmeticForwardReservoir.reservoir h M b T Z k r c) (ArithmeticFixedTowerReserve.reservoir ArithmeticHistoryStandardBounds.fixed_height g U d V (ArithmeticHistoryStandardStart.start M) p w c)))))))))).
Lemma inputs_rename W R Z P Q K S n t v u z x c y h M b T k r g U d V p w rho : rename_formula rho (inputs W R Z P Q K S n t v u z x c y h M b T k r g U d V p w)=inputs (rename_term rho W) (rename_term rho R) (rename_term rho Z) (rename_term rho P) (rename_term rho Q) (rename_term rho K) (rename_term rho S) (rename_term rho n) (rename_term rho t) (rename_term rho v) (rename_term rho u) (rename_term rho z) (rename_term rho x) (rename_term rho c) (rename_term rho y) (rename_term rho h) (rename_term rho M) (rename_term rho b) (rename_term rho T) (rename_term rho k) (rename_term rho r) (rename_term rho g) (rename_term rho U) (rename_term rho d) (rename_term rho V) (rename_term rho p) (rename_term rho w).
Proof. unfold inputs;cbn [rename_formula];rewrite model_rename,!fact_rename,
 ArithmeticStandardChainSyntax.common_rename,ArithmeticReadbackCommonChain.result_rename,
 capacities_rename,!ArithmeticTowerRowSyntax.segment_rename,
 ArithmeticForwardReservoir.reservoir_rename,ArithmeticFixedTowerReserve.reservoir_rename,
 ArithmeticHistoryStandardStart.start_rename;reflexivity. Qed.
Definition original G W R Z P Q K S n t v u z x c y h M b T k r g U d V p w (HI:derives G (inputs W R Z P Q K S n t v u z x c y h M b T k r g U d V p w)) : derives G (model W R (Succ W)).
Proof. do 0 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition body_scope G W R Z P Q K S n t v u z x c y h M b T k r g U d V p w (HI:derives G (inputs W R Z P Q K S n t v u z x c y h M b T k r g U d V p w)) : derives G (fact R (Succ W) Scope [Succ n;v]).
Proof. do 1 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition argument_scope G W R Z P Q K S n t v u z x c y h M b T k r g U d V p w (HI:derives G (inputs W R Z P Q K S n t v u z x c y h M b T k r g U d V p w)) : derives G (fact R (Succ W) Scope [n;z]).
Proof. do 2 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition common G W R Z P Q K S n t v u z x c y h M b T k r g U d V p w (HI:derives G (inputs W R Z P Q K S n t v u z x c y h M b T k r g U d V p w)) : derives G (ArithmeticStandardChainSyntax.common Z P Q K S).
Proof. do 3 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition source_readback G W R Z P Q K S n t v u z x c y h M b T k r g U d V p w (HI:derives G (inputs W R Z P Q K S n t v u z x c y h M b T k r g U d V p w)) : derives G (ArithmeticReadbackCommonChain.result Z P Q S n x c y).
Proof. do 4 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition source_substitution G W R Z P Q K S n t v u z x c y h M b T k r g U d V p w (HI:derives G (inputs W R Z P Q K S n t v u z x c y h M b T k r g U d V p w)) : derives G (fact P (Succ Z) Substitute [Zero;u;t;x]).
Proof. do 5 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition capacity G W R Z P Q K S n t v u z x c y h M b T k r g U d V p w (HI:derives G (inputs W R Z P Q K S n t v u z x c y h M b T k r g U d V p w)) : derives G (capacities W Z).
Proof. do 6 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition forward_segment G W R Z P Q K S n t v u z x c y h M b T k r g U d V p w (HI:derives G (inputs W R Z P Q K S n t v u z x c y h M b T k r g U d V p w)) : derives G (ArithmeticTowerSyntax.segment h M b T).
Proof. do 7 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition history_segment G W R Z P Q K S n t v u z x c y h M b T k r g U d V p w (HI:derives G (inputs W R Z P Q K S n t v u z x c y h M b T k r g U d V p w)) : derives G (ArithmeticTowerSyntax.segment g U d V).
Proof. do 8 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition forward_reserve G W R Z P Q K S n t v u z x c y h M b T k r g U d V p w (HI:derives G (inputs W R Z P Q K S n t v u z x c y h M b T k r g U d V p w)) : derives G (ArithmeticForwardReservoir.reservoir h M b T Z k r c).
Proof. do 9 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition history_reserve G W R Z P Q K S n t v u z x c y h M b T k r g U d V p w (HI:derives G (inputs W R Z P Q K S n t v u z x c y h M b T k r g U d V p w)) : derives G (ArithmeticFixedTowerReserve.reservoir ArithmeticHistoryStandardBounds.fixed_height g U d V (ArithmeticHistoryStandardStart.start M) p w c).
Proof. do 10 apply and_right in HI;exact HI. Defined.
Definition answer Z P U n v z y a:=And (fact P (Succ Z) Substitute [Zero;z;v;a])
 (And (fact P (Succ Z) Scope [n;a]) (ArithmeticConstructedStandardReadbackSyntax.package U n a y)).
Definition output W Z P U n v z y:=BEx (ArithmeticCountedModelBounds.sub W)
 (answer (shift_term Z) (shift_term P) (shift_term U) (shift_term n)
 (shift_term v) (shift_term z) (shift_term y) (Var 0)).
Lemma answer_rename Z P U n v z y a rho : rename_formula rho (answer Z P U n v z y a)=answer (rename_term rho Z) (rename_term rho P) (rename_term rho U) (rename_term rho n) (rename_term rho v) (rename_term rho z) (rename_term rho y) (rename_term rho a).
Proof. unfold answer;cbn [rename_formula];rewrite !fact_rename,ArithmeticConstructedStandardReadbackSyntax.package_rename;reflexivity. Qed.
Lemma answer_subst Z P U n v z y a rho : subst_formula rho (answer Z P U n v z y a)=answer (subst_term rho Z) (subst_term rho P) (subst_term rho U) (subst_term rho n) (subst_term rho v) (subst_term rho z) (subst_term rho y) (subst_term rho a).
Proof. unfold answer;cbn [subst_formula];rewrite !fact_subst,ArithmeticConstructedStandardReadbackSyntax.package_subst;reflexivity. Qed.
Lemma output_rename W Z P U n v z y rho : rename_formula rho (output W Z P U n v z y)=output (rename_term rho W) (rename_term rho Z) (rename_term rho P) (rename_term rho U) (rename_term rho n) (rename_term rho v) (rename_term rho z) (rename_term rho y).
Proof. unfold output,BEx;cbn [rename_formula];rewrite answer_rename,!rename_shift,ArithmeticCountedModelBounds.sub_rename;reflexivity. Qed.
Lemma output_subst W Z P U n v z y rho : subst_formula rho (output W Z P U n v z y)=output (subst_term rho W) (subst_term rho Z) (subst_term rho P) (subst_term rho U) (subst_term rho n) (subst_term rho v) (subst_term rho z) (subst_term rho y).
Proof. unfold output,BEx;cbn [subst_formula];rewrite answer_subst,!lift_shift,ArithmeticCountedModelBounds.sub_subst;reflexivity. Qed.
Definition introduce G W Z P U n v z y a (BA:derives G (Le a (ArithmeticCountedModelBounds.sub W)))
 (HA:derives G (answer Z P U n v z y a)) : derives G (output W Z P U n v z y).
Proof. apply (ex_intro _ _ a);cbn [inst subst_formula subst_term replace_zero];rewrite answer_subst,!instantiate_shift_term;cbn [subst_term replace_zero];apply and_intro;assumption. Defined.
Definition from_path G W R Z P Q K S n t v u z x c y h M b T k r g U d V p w a j
 (HI:derives G (inputs W R Z P Q K S n t v u z x c y h M b T k r g U d V p w))
 (HS:derives G (fact P (Succ Z) Substitute [Zero;z;v;a]))
 (HA:derives G (fact P (Succ Z) Scope [n;a]))
 (HP:derives G (ArithmeticStandardProgram.fact Z S n x j a)) : derives G (answer Z P U n v z y a).
Proof.
 apply and_intro;[exact HS|apply and_intro;[exact HA|]].
 eapply ArithmeticReadbackForwardAdapter.from_result.
 - exact (common G W R Z P Q K S n t v u z x c y h M b T k r g U d V p w HI).
 - exact (source_readback G W R Z P Q K S n t v u z x c y h M b T k r g U d V p w HI).
 - exact HA.
 - exact HP.
 - exact (forward_segment G W R Z P Q K S n t v u z x c y h M b T k r g U d V p w HI).
 - exact (history_segment G W R Z P Q K S n t v u z x c y h M b T k r g U d V p w HI).
 - exact (forward_reserve G W R Z P Q K S n t v u z x c y h M b T k r g U d V p w HI).
 - exact (history_reserve G W R Z P Q K S n t v u z x c y h M b T k r g U d V p w HI).
Defined.
Definition from_counted G W R Z P Q K S n t v u z x c y h M b T k r g U d V p w a l
 (HI:derives G (inputs W R Z P Q K S n t v u z x c y h M b T k r g U d V p w))
 (HS:derives G (fact P (Succ Z) Substitute [Zero;z;v;a]))
 (HA:derives G (fact P (Succ Z) Scope [n;a]))
 (HP:derives G (ArithmeticReadbackCommonChain.counted Z S n x l a)) : derives G (answer Z P U n v z y a).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S HS) as PS;rewrite fact_rename in PS.
 pose proof (renaming _ _ Datatypes.S HA) as PA;rewrite fact_rename in PA.
 unfold ArithmeticReadbackCommonChain.counted in HP;eapply ex_elim;[exact HP|].
 unfold shift_formula;rewrite answer_rename.
 eapply from_path;[relax PI|relax PS|relax PA|eapply and_right;apply here].
Defined.
Definition counted_transport G W D E F J Z P Q K S n a x l b
 (HM:derives G (ArithmeticStandardChainSyntax.chain (ArithmeticCountedModelBounds.common W)
  (ArithmeticCountedModelBounds.normal W) (ArithmeticCountedModelBounds.path W) (ArithmeticCountedModelBounds.standard W) D E F J))
 (HN:derives G (ArithmeticStandardChainSyntax.common Z P Q K S))
 (HC:derives G (ArithmeticStandardChainSyntax.covers Z (ArithmeticCountedModelBounds.common W)
  (ArithmeticCountedModelBounds.normal W) (ArithmeticCountedModelBounds.path W) (ArithmeticCountedModelBounds.standard W)))
 (EQ:derives G (Eq a x))
 (HP:derives G (ArithmeticReadbackCommonChain.counted (ArithmeticCountedModelBounds.standard W) J n a l b)) :
 derives G (ArithmeticReadbackCommonChain.counted Z S n x l b).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite ArithmeticStandardChainSyntax.chain_rename,
  ArithmeticCountedModelBounds.common_rename,ArithmeticCountedModelBounds.normal_rename,
  ArithmeticCountedModelBounds.path_rename,ArithmeticCountedModelBounds.standard_rename in PM.
 pose proof (renaming _ _ Datatypes.S HN) as PN;rewrite ArithmeticStandardChainSyntax.common_rename in PN.
 pose proof (renaming _ _ Datatypes.S HC) as PC;rewrite ArithmeticStandardChainSyntax.covers_rename,
  ArithmeticCountedModelBounds.common_rename,ArithmeticCountedModelBounds.normal_rename,
  ArithmeticCountedModelBounds.path_rename,ArithmeticCountedModelBounds.standard_rename in PC.
 pose proof (renaming _ _ Datatypes.S EQ) as PE;cbn [rename_formula] in PE.
 unfold ArithmeticReadbackCommonChain.counted in HP;eapply ex_elim;[exact HP|].
 unfold shift_formula;rewrite ArithmeticReadbackCommonChain.counted_rename.
 eapply ArithmeticReadbackCommonChain.counted_intro;[eapply and_left;apply here|].
 eapply ArithmeticStandardBounds.transport;[apply eq_reflexivity|relax PE|apply eq_reflexivity|apply eq_reflexivity|].
 eapply ArithmeticStandardChainTransport.standard_fact;[relax PM|relax PN|relax PC|].
 rewrite <-ArithmeticCountedModelBounds.standard_rename;eapply and_right;apply here.
Defined.
Definition from_point G W R Z P Q K S n t v u z x c y h M b T k r g U d V p w j l D A E F J L a bb z0
 (HI:derives G (inputs W R Z P Q K S n t v u z x c y h M b T k r g U d V p w))
 (HP:derives G (ArithmeticConstructedSubstitutionSyntax.point W n Zero u z l t j v D A E F J L a bb z0)) :
 derives G (output W Z P U n v z y).
Proof.
 pose proof (original G W R Z P Q K S n t v u z x c y h M b T k r g U d V p w HI) as MR.
 pose proof (common G W R Z P Q K S n t v u z x c y h M b T k r g U d V p w HI) as MC.
 pose proof (ArithmeticStandardChainSyntax.original G Z Z Z Z P Q K S MC) as MP.
 pose proof (capacity G W R Z P Q K S n t v u z x c y h M b T k r g U d V p w HI) as HC.
 pose proof (and_left _ _ _ HC) as BW.
 pose proof (and_left _ _ _ (and_right _ _ _ HC)) as BC.
 pose proof (ArithmeticScopeCarrier.carrier_bound G _ Z BC) as BD.
 assert (WZ:derives G (Le W Z)) by (eapply transitive;[exact BW|exact BD]).
 pose proof (and_left _ _ _ HP) as MD.
 pose proof HP as HSa;do 6 apply and_right in HSa;apply and_left in HSa.
 pose proof HP as HSb;do 7 apply and_right in HSb;apply and_left in HSb.
 pose proof (ArithmeticModelCarrier.original_fact G (ArithmeticCountedModelBounds.sub W) Z D P Substitute [Zero;u;t;a] BD MD MP HSa) as HA.
 pose proof (ArithmeticModelCarrier.original_fact G (ArithmeticCountedModelBounds.sub W) Z D P Substitute [Zero;z;v;bb] BD MD MP HSb) as HB.
 pose proof (ArithmeticSubstitutionFunctionality.substitution_unique G Z P Zero u t a x MP HA (source_substitution G W R Z P Q K S n t v u z x c y h M b T k r g U d V p w HI)) as EQ.
 pose proof (ArithmeticModelCarrier.original_fact G W (ArithmeticCountedModelBounds.sub W) R D Scope [Succ n;v] BW MR MD (body_scope G W R Z P Q K S n t v u z x c y h M b T k r g U d V p w HI)) as SV.
 pose proof (ArithmeticModelCarrier.original_fact G W Z R P Scope [n;z] WZ MR MP (argument_scope G W R Z P Q K S n t v u z x c y h M b T k r g U d V p w HI)) as SZ.
 pose proof (ArithmeticSubstitutionScope.scope_substitute G (ArithmeticCountedModelBounds.sub W) Z D P n Zero z v bb BC MD MP (zero G n) SV SZ HSb) as SB.
 assert (CH:derives G (ArithmeticStandardChainSyntax.chain (ArithmeticCountedModelBounds.common W)
  (ArithmeticCountedModelBounds.normal W) (ArithmeticCountedModelBounds.path W) (ArithmeticCountedModelBounds.standard W) E F J L)).
 { apply and_intro;[pose proof HP as H0;do 2 apply and_right in H0;eapply and_left;exact H0|].
    apply and_intro;[pose proof HP as H0;do 3 apply and_right in H0;eapply and_left;exact H0|].
    apply and_intro;pose proof HP as H0;[do 4 apply and_right in H0|do 5 apply and_right in H0];eapply and_left;exact H0. }
 pose proof HP as CT;do 9 apply and_right in CT.
 pose proof (counted_transport G W E F J L Z P Q K S n a x (ArithmeticStandardSubstitutionBudget.charge j z0 l) bb CH MC
  (and_right _ _ _ (and_right _ _ _ HC)) EQ CT) as PATH.
 eapply introduce.
 - apply ArithmeticDiscreteOrder.reflects;exact (field_bound G D (Succ (ArithmeticCountedModelBounds.sub W)) Substitute [Zero;z;v;bb] 3 HSb).
 - exact (from_counted G W R Z P Q K S n t v u z x c y h M b T k r g U d V p w bb (ArithmeticStandardSubstitutionBudget.charge j z0 l) HI HB SB PATH).
Defined.
Definition from_package G W R Z P Q K S n t v u z x c y h M b T k r g U d V p w j l
 (HI:derives G (inputs W R Z P Q K S n t v u z x c y h M b T k r g U d V p w))
 (HP:derives G (ArithmeticConstructedSubstitutionSyntax.package W n Zero u z l t j v)) :
 derives G (output W Z P U n v z y).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 9 (ArithmeticConstructedSubstitutionSyntax.storage W) G _ HI) as PI;
 unfold ArithmeticQuantifierBlocks.raise in PI;rewrite inputs_rename in PI.
 unfold ArithmeticConstructedSubstitutionSyntax.package in HP.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HP].
 unfold ArithmeticQuantifierBlocks.raise;rewrite output_rename.
 eapply from_point;[relax PI|apply here].
Defined.
Definition from_inner G W R Z P Q K S n t v u z x c y h M b T k r g U d V p w j d0
 (HI:derives G (inputs W R Z P Q K S n t v u z x c y h M b T k r g U d V p w))
 (HP:derives G (ArithmeticReadbackSubstitutionTransport.inner W n t v u z j d0)) :
 derives G (output W Z P U n v z y).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 unfold ArithmeticReadbackSubstitutionTransport.inner in HP;eapply ex_elim;[exact HP|].
 unfold shift_formula;rewrite output_rename.
 eapply from_package;[relax PI|eapply and_right;apply here].
Defined.
Definition complete G W R Z P Q K S n t v u z x c y h M b T k r g U d V p w c0 d0
 (HI:derives G (inputs W R Z P Q K S n t v u z x c y h M b T k r g U d V p w))
 (HP:derives G (ArithmeticReadbackSubstitutionTransport.result W n t v u z c0 d0)) :
 derives G (output W Z P U n v z y).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 unfold ArithmeticReadbackSubstitutionTransport.result in HP;eapply ex_elim;[exact HP|].
 unfold shift_formula;rewrite output_rename.
 eapply from_inner;[relax PI|eapply and_right;apply here].
Defined.
Definition construct G W R Z P Q K S n t v u z x c y h M b T k r g U d V p w N0 H0 S0 c0 d0
 (HI:derives G (inputs W R Z P Q K S n t v u z x c y h M b T k r g U d V p w))
 (HM:derives G (ArithmeticStandardChainSyntax.common W R N0 H0 S0))
 (HB:derives G (ArithmeticReadbackCommonChain.result W R N0 S0 (Succ n) t c0 v))
 (HU:derives G (ArithmeticReadbackCommonChain.result W R N0 S0 n u d0 z)) :
 derives G (output W Z P U n v z y).
Proof. eapply complete;[exact HI|].
 exact (ArithmeticReadbackSubstitutionTransport.from_results G W R N0 H0 S0 n t v u z c0 d0 HM HB HU).
Defined.
End ArithmeticSubstitutionReadbackSquare.
Print Assumptions ArithmeticSubstitutionReadbackSquare.from_point.
Print Assumptions ArithmeticSubstitutionReadbackSquare.construct.
