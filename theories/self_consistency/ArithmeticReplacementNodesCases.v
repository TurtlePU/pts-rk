(** Structural replacement cases derive bounded output counts from input counts and the actual environment invariant. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallSyntax ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermNodesProgram ArithmeticTermNodesBounds
 ArithmeticTermNodesViews ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticCallCongruence ArithmeticStructuralCallBounds ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.
From PTSrk.SelfConsistency Require Import ArithmeticDigitBounds ArithmeticAdditionCancellation.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticDomainDeductions ArithmeticHornProofs ArithmeticStrongInduction ArithmeticCheckerInversion ArithmeticHornCases ArithmeticClauseArguments ArithmeticScopeConstructors ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticFactTransport ArithmeticHornInstanceSyntax ArithmeticClauseInvariant ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeHornConstruction ArithmeticEnvironmentNodesProgram ArithmeticBoundedTermNodes.
From PTSrk.SelfConsistency Require Import ArithmeticRawReplacementProgram ArithmeticEnvironmentNodes.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentNodesSetup.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentNodesPreservation ArithmeticProductComparison ArithmeticReadbackMassLinear ArithmeticReplacementNodeAssembly.
From PTSrk.SelfConsistency Require Import ArithmeticReplacementNodesSyntax.
Module ArithmeticReplacementNodesCases.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming.
Import ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation.
Import StructuralCodes ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticHornProofs.ArithmeticHornProofs ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticCheckerInversion.ArithmeticCheckerInversion ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticShiftNodesSyntax.ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.

Import ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeHornConstruction.ArithmeticRelativeHornConstruction ArithmeticEnvironmentNodesProgram.ArithmeticEnvironmentNodesProgram.

Import ArithmeticEnvironmentNodesSetup.ArithmeticEnvironmentNodesSetup.
Import ArithmeticReplacementNodesSyntax.ArithmeticReplacementNodesSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Definition node_values G P K q t n m E F a b x y d i j
 (HM:derives G (conditions P)) (HC:derives G (capacity P K))
 (HP:derives G (before (property P K) t))
 (DA:derives G (Le (Succ a) t)) (DB:derives G (Le (Succ b) t))
 (FA:derives G (replacement P n E a x)) (FB:derives G (replacement P m F b y))
 (HL:derives G (listed P E)) (HR:derives G (listed P F))
 (HU:derives G (Le (binary (tag q) x y) (raw_bound P)))
 (HB:derives G (Le (Mul d (entry_bound P)) K))
 (IP:derives G (ArithmeticTermNodesViews.point (node_bound P) (node_table P) d a b i j)) :
 derives G (result P d (binary (tag q) x y)).
Proof.
 pose proof (and_left _ _ _ IP) as ES.
 assert (BG:derives G (Le (Mul (Succ (Add i j)) (entry_bound P)) K)).
 { eapply left_equality;[apply multiplication_left;exact ES|exact HB]. }
 eapply result_count;[apply symmetry;exact ES|].
 eapply ArithmeticReplacementNodeAssembly.node;[exact (node_model G P HM)|exact (entry_positive G P HM)| | |].
 - eapply output_head;[exact HC|exact HU|exact BG].
 - eapply use_at;[eapply prior_value;[exact HP|exact DA]|exact HL|eapply and_left;eapply and_right;exact IP|exact FA|].
   eapply child_guard;[apply successor_right,extend_right|exact BG].
 - eapply use_at;[eapply prior_value;[exact HP|exact DB]|exact HR|eapply and_right;eapply and_right;exact IP|exact FB|].
   eapply child_guard;[apply successor_right,extend_left|exact BG].
Defined.
Definition node_result G P K q t n m E F a b x y d
 (HM:derives G (conditions P)) (HC:derives G (capacity P K))
 (HP:derives G (before (property P K) t))
 (DA:derives G (Le (Succ a) t)) (DB:derives G (Le (Succ b) t))
 (FA:derives G (replacement P n E a x)) (FB:derives G (replacement P m F b y))
 (HL:derives G (listed P E)) (HR:derives G (listed P F))
 (HU:derives G (Le (binary (tag q) x y) (raw_bound P)))
 (HB:derives G (Le (Mul d (entry_bound P)) K))
 (HN:derives G (count P (binary (tag q) a b) d)) : derives G (result P d (binary (tag q) x y)).
Proof.
 pose proof (ArithmeticTermNodesViews.node_view G q (node_bound P) (node_table P) a b d (node_model G P HM) HN) as HV.
 pose proof (push 2 (node_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 2 (node_bound P) G _ HC) as PHC;unfold raise in PHC;rewrite capacity_rename in PHC.
 pose proof (push 2 (node_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 pose proof (push 2 (node_bound P) G _ DA) as PDA;unfold raise in PDA;cbn [rename_formula rename_term] in PDA.
 pose proof (push 2 (node_bound P) G _ DB) as PDB;unfold raise in PDB;cbn [rename_formula rename_term] in PDB.
 pose proof (push 2 (node_bound P) G _ FA) as PFA;unfold raise in PFA;rewrite replacement_rename in PFA.
 pose proof (push 2 (node_bound P) G _ FB) as PFB;unfold raise in PFB;rewrite replacement_rename in PFB.
 pose proof (push 2 (node_bound P) G _ HL) as PHL;unfold raise in PHL;rewrite listed_rename in PHL.
 pose proof (push 2 (node_bound P) G _ HR) as PHR;unfold raise in PHR;rewrite listed_rename in PHR.
 pose proof (push 2 (node_bound P) G _ HU) as PHU;unfold raise in PHU;cbn [rename_formula] in PHU;rewrite binary_rename in PHU.
 pose proof (push 2 (node_bound P) G _ HB) as PHB;unfold raise in PHB;cbn [rename_formula rename_term] in PHB.
 unfold ArithmeticTermNodesViews.view in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite result_rename,binary_rename.
 eapply node_values;[relax PHM|relax PHC|relax PHP|relax PDA|relax PDB|relax PFA|relax PFB|relax PHL|relax PHR|relax PHU|relax PHB|apply here].
Defined.
Definition sort_branch G P K t n E u d
 (HM:derives G (conditions P)) (HC:derives G (capacity P K))
 (HL:derives G (listed P E)) (HN:derives G (count P t d))
 (HF:derives G (replacement P n E t u)) (HB:derives G (Le (Mul d (entry_bound P)) K)) :
 branch ArithmeticRawReplacementProgram.sort_rule G (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P))
 (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;u]) (result P d u).
Proof.
 pose proof (push 3 (raw_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 3 (raw_bound P) G _ HL) as PHL;unfold raise in PHL;rewrite listed_rename in PHL.
 pose proof (push 3 (raw_bound P) G _ HN) as PHN;unfold raise in PHN;rewrite count_rename in PHN.
 pose proof (push 3 (raw_bound P) G _ HF) as PHF;unfold raise in PHF;rewrite replacement_rename in PHF.
 unfold branch,raise;rewrite result_rename.
 match goal with |-derives ?G _=>
 pose proof (argument G ArithmeticRawReplacementProgram.sort_rule (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] [n;E;t;u] 2 eq_refl (here _ _)) as EI;
 pose proof (argument G ArithmeticRawReplacementProgram.sort_rule (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] [n;E;t;u] 3 eq_refl (here _ _)) as EO;
 assert (NC:derives G (count (up_parameters 3 P) (unary TSort (Var 2)) (up 3 d))) by
 (eapply ArithmeticTermNodesBounds.transport;[apply symmetry;exact EI|apply eq_reflexivity|relax PHN]);
 pose proof (ArithmeticTermNodesViews.leaf_count G false (node_bound (up_parameters 3 P)) (node_table (up_parameters 3 P)) (Var 2) (up 3 d) (node_model G (up_parameters 3 P) (under _ _ _ PHM)) NC) as ES end.
 eapply result_output;[exact EO|].
 eapply result_count;[apply symmetry;exact ES|].
 eapply (ArithmeticBoundedTermNodes.leaf _ _ _ _ false);[apply node_model;relax PHM| |].
 - apply ArithmeticReadbackMassLinear.one_coefficient;apply entry_positive;relax PHM.
 - apply count_head;[relax PHM| |apply entry_positive;relax PHM].
   eapply transitive;[|apply extend_left].
   eapply left_equality;[apply symmetry;exact EO|].
   apply reflects;exact (ArithmeticCheckerFacts.field_bound _ (raw_table (up_parameters 3 P)) (Succ (raw_bound (up_parameters 3 P))) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [up 3 n;up 3 E;up 3 t;up 3 u] 3 (under _ _ _ PHF)).
Defined.
Definition variable_branch G P K t n E u d
 (HM:derives G (conditions P)) (HC:derives G (capacity P K))
 (HL:derives G (listed P E)) (HN:derives G (count P t d))
 (HF:derives G (replacement P n E t u)) (HB:derives G (Le (Mul d (entry_bound P)) K)) :
 branch ArithmeticRawReplacementProgram.variable_rule G (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P))
 (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;u]) (result P d u).
Proof.
 pose proof (push 5 (raw_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 5 (raw_bound P) G _ HL) as PHL;unfold raise in PHL;rewrite listed_rename in PHL.
 pose proof (push 5 (raw_bound P) G _ HN) as PHN;unfold raise in PHN;rewrite count_rename in PHN.
 pose proof (push 5 (raw_bound P) G _ HF) as PHF;unfold raise in PHF;rewrite replacement_rename in PHF.
 unfold branch,raise;rewrite result_rename.
 match goal with |-derives ?G _=>
 pose proof (argument G ArithmeticRawReplacementProgram.variable_rule (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;unary TVar (Var 2);Var 4] [n;E;t;u] 2 eq_refl (here _ _)) as EI;
 pose proof (argument G ArithmeticRawReplacementProgram.variable_rule (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;unary TVar (Var 2);Var 4] [n;E;t;u] 3 eq_refl (here _ _)) as EO;
 assert (NC:derives G (count (up_parameters 5 P) (unary TVar (Var 2)) (up 5 d))) by
 (eapply ArithmeticTermNodesBounds.transport;[apply symmetry;exact EI|apply eq_reflexivity|relax PHN]);
 pose proof (ArithmeticTermNodesViews.leaf_count G true (node_bound (up_parameters 5 P)) (node_table (up_parameters 5 P)) (Var 2) (up 5 d) (node_model G (up_parameters 5 P) (under _ _ _ PHM)) NC) as ES end.
 eapply result_output;[exact EO|].
 eapply result_count;[apply symmetry;exact ES|].
 match goal with |-derives ?G _=>
 pose proof (argument G ArithmeticRawReplacementProgram.variable_rule (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;unary TVar (Var 2);Var 4] [n;E;t;u] 1 eq_refl (here _ _)) as EE;
 pose proof (recursive_premise G ArithmeticRawReplacementProgram.variable_rule (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;u])
 0 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Get) [Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HG end.
 eapply ArithmeticBoundedTermNodes.enlarge;[apply ArithmeticReadbackMassLinear.one_coefficient,reflexive|].
 eapply ArithmeticEnvironmentNodesPreservation.get;[relax PHM| |exact HG].
 eapply listed_equal;[apply symmetry;exact EE|relax PHL].
Defined.
Lemma binder_size lam : local_count (body (ArithmeticRawReplacementProgram.binder_rule lam))=7.
Proof. destruct lam;reflexivity. Qed.
Lemma binder_tag (lam:bool) : tag (if lam then LamNode else PiNode)=(if lam then TLam else TPi).
Proof. destruct lam;reflexivity. Qed.
Definition binder_branch G P K lam t n E u d
 (HM:derives G (conditions P)) (HC:derives G (capacity P K))
 (HP:derives G (before (property P K) t))
 (HL:derives G (listed P E)) (HN:derives G (count P t d))
 (HF:derives G (replacement P n E t u)) (HB:derives G (Le (Mul d (entry_bound P)) K)) :
 branch (ArithmeticRawReplacementProgram.binder_rule lam) G (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P))
 (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;u]) (result P d u).
Proof.
 pose proof (push 7 (raw_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 7 (raw_bound P) G _ HC) as PHC;unfold raise in PHC;rewrite capacity_rename in PHC.
 pose proof (push 7 (raw_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 pose proof (push 7 (raw_bound P) G _ HL) as PHL;unfold raise in PHL;rewrite listed_rename in PHL.
 pose proof (push 7 (raw_bound P) G _ HN) as PHN;unfold raise in PHN;rewrite count_rename in PHN.
 pose proof (push 7 (raw_bound P) G _ HF) as PHF;unfold raise in PHF;rewrite replacement_rename in PHF.
 pose proof (push 7 (raw_bound P) G _ HB) as PHB;unfold raise in PHB;cbn [rename_formula rename_term] in PHB.
 unfold branch;rewrite binder_size;unfold raise;rewrite result_rename.
 match goal with |-derives ?G _=>
 pose proof (argument G (ArithmeticRawReplacementProgram.binder_rule lam) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;binary (if lam then TLam else TPi) (Var 2) (Var 3);binary (if lam then TLam else TPi) (Var 4) (Var 5)] [n;E;t;u] 1 ltac:(destruct lam;reflexivity) (here _ _)) as EE;
 pose proof (argument G (ArithmeticRawReplacementProgram.binder_rule lam) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;binary (if lam then TLam else TPi) (Var 2) (Var 3);binary (if lam then TLam else TPi) (Var 4) (Var 5)] [n;E;t;u] 2 ltac:(destruct lam;reflexivity) (here _ _)) as EI;
 pose proof (argument G (ArithmeticRawReplacementProgram.binder_rule lam) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;binary (if lam then TLam else TPi) (Var 2) (Var 3);binary (if lam then TLam else TPi) (Var 4) (Var 5)] [n;E;t;u] 3 ltac:(destruct lam;reflexivity) (here _ _)) as EO;
 pose proof (recursive_premise G (ArithmeticRawReplacementProgram.binder_rule lam) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;u])
 0 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;Var 2;Var 4] ltac:(destruct lam;cbn;lia) ltac:(destruct lam;reflexivity) (here _ _)) as FA;
 pose proof (recursive_premise G (ArithmeticRawReplacementProgram.binder_rule lam) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;u])
 2 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Succ (Var 0);binary GExtend (Var 6) (unary TVar (nc 0));Var 3;Var 5] ltac:(destruct lam;cbn;lia) ltac:(destruct lam;reflexivity) (here _ _)) as FB;
 pose proof (recursive_premise G (ArithmeticRawReplacementProgram.binder_rule lam) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;u])
 1 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Map) [Var 1;Var 6] ltac:(destruct lam;cbn;lia) ltac:(destruct lam;reflexivity) (here _ _)) as FM end.
 rewrite binder_size in EE,EI,EO,FA,FB,FM.
 cbn [nth] in EE,EI,EO.
 rewrite <-binder_tag in EI,EO.
 match goal with |-derives ?G _=>assert (LL:derives G (listed (up_parameters 7 P) (Var 1))) by
 (eapply listed_equal;[apply symmetry;exact EE|relax PHL]) end.
 eapply result_output;[exact EO|].
 eapply (node_result _ _ _ (if lam then LamNode else PiNode));[relax PHM|relax PHC|relax PHP| | |exact FA|exact FB|exact LL| | |relax PHB|].
 - eapply right_equality;[exact EI|apply first_bound].
 - eapply right_equality;[exact EI|apply second_bound].
 - eapply ArithmeticEnvironmentNodesPreservation.lift;[relax PHM|exact LL|exact FM|].
   apply reflects;exact (ArithmeticCheckerFacts.field_bound _ (raw_table (up_parameters 7 P)) (Succ (raw_bound (up_parameters 7 P))) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Succ (Var 0);binary GExtend (Var 6) (unary TVar (nc 0));Var 3;Var 5] 1 FB).
 - eapply left_equality;[apply symmetry;exact EO|].
   apply reflects;exact (ArithmeticCheckerFacts.field_bound _ (raw_table (up_parameters 7 P)) (Succ (raw_bound (up_parameters 7 P))) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [up 7 n;up 7 E;up 7 t;up 7 u] 3 (under _ _ _ PHF)).
 - eapply ArithmeticTermNodesBounds.transport;[apply symmetry;exact EI|apply eq_reflexivity|relax PHN].
Defined.
Definition application_branch G P K t n E u d
 (HM:derives G (conditions P)) (HC:derives G (capacity P K))
 (HP:derives G (before (property P K) t))
 (HL:derives G (listed P E)) (HN:derives G (count P t d))
 (HF:derives G (replacement P n E t u)) (HB:derives G (Le (Mul d (entry_bound P)) K)) :
 branch ArithmeticRawReplacementProgram.application_rule G (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P))
 (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;u]) (result P d u).
Proof.
 pose proof (push 6 (raw_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 6 (raw_bound P) G _ HC) as PHC;unfold raise in PHC;rewrite capacity_rename in PHC.
 pose proof (push 6 (raw_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 pose proof (push 6 (raw_bound P) G _ HL) as PHL;unfold raise in PHL;rewrite listed_rename in PHL.
 pose proof (push 6 (raw_bound P) G _ HN) as PHN;unfold raise in PHN;rewrite count_rename in PHN.
 pose proof (push 6 (raw_bound P) G _ HF) as PHF;unfold raise in PHF;rewrite replacement_rename in PHF.
 pose proof (push 6 (raw_bound P) G _ HB) as PHB;unfold raise in PHB;cbn [rename_formula rename_term] in PHB.
 unfold branch;unfold raise;rewrite result_rename.
 match goal with |-derives ?G _=>
 pose proof (argument G ArithmeticRawReplacementProgram.application_rule (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;binary TApp (Var 2) (Var 3);binary TApp (Var 4) (Var 5)] [n;E;t;u] 1 eq_refl (here _ _)) as EE;
 pose proof (argument G ArithmeticRawReplacementProgram.application_rule (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;binary TApp (Var 2) (Var 3);binary TApp (Var 4) (Var 5)] [n;E;t;u] 2 eq_refl (here _ _)) as EI;
 pose proof (argument G ArithmeticRawReplacementProgram.application_rule (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;binary TApp (Var 2) (Var 3);binary TApp (Var 4) (Var 5)] [n;E;t;u] 3 eq_refl (here _ _)) as EO;
 pose proof (recursive_premise G ArithmeticRawReplacementProgram.application_rule (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;u])
 0 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;Var 2;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as FA;
 pose proof (recursive_premise G ArithmeticRawReplacementProgram.application_rule (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;t;u])
 1 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [Var 0;Var 1;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as FB end.
 cbn [nth] in EE,EI,EO.
 match goal with |-derives ?G _=>assert (LL:derives G (listed (up_parameters 6 P) (Var 1))) by
 (eapply listed_equal;[apply symmetry;exact EE|relax PHL]) end.
 eapply result_output;[exact EO|].
 eapply (node_result _ _ _ AppNode);[relax PHM|relax PHC|relax PHP| | |exact FA|exact FB|exact LL| | |relax PHB|].
 - eapply right_equality;[exact EI|apply first_bound].
 - eapply right_equality;[exact EI|apply second_bound].
 - exact LL.
 - eapply left_equality;[apply symmetry;exact EO|].
   apply reflects;exact (ArithmeticCheckerFacts.field_bound _ (raw_table (up_parameters 6 P)) (Succ (raw_bound (up_parameters 6 P))) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) [up 6 n;up 6 E;up 6 t;up 6 u] 3 (under _ _ _ PHF)).
 - eapply ArithmeticTermNodesBounds.transport;[apply symmetry;exact EI|apply eq_reflexivity|relax PHN].
Defined.
End ArithmeticReplacementNodesCases.
