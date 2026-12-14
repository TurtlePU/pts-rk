(** Construct the actual reordered Substitute/ReadN square with fixed capacities. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticDigitSubstitution ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticNormalizedFacts ArithmeticStandardProgram ArithmeticStandardChainSyntax ArithmeticCallBounds
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks
 ArithmeticReadbackCommonChain ArithmeticForwardState ArithmeticElementaryForwardSyntax
 ArithmeticElementaryForwardCapacity ArithmeticWitnessAssignments.
From PTSrk.SelfConsistency Require Import ArithmeticElementaryReadbackForwardSyntax ArithmeticElementaryReadbackForward ArithmeticSubstitutionReadbackSquare ArithmeticCountedModelBounds ArithmeticHornModelSubstitution ArithmeticNeutralTraceSetup.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
From PTSrk.SelfConsistency Require Import ArithmeticElementarySubstitutionSquareSyntax ArithmeticConstructedSubstitutionSyntax ArithmeticReadbackSubstitutionTransport ArithmeticModelCarrier ArithmeticScopeCarrier ArithmeticSubstitutionScope ArithmeticSubstitutionFunctionality ArithmeticStandardSubstitutionBudget.
Module ArithmeticElementarySubstitutionSquare.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.



Import ArithmeticElementarySubstitutionSquareSyntax.ArithmeticElementarySubstitutionSquareSyntax.
Definition from_path G f a j (HI:derives G (inputs f))
 (HS:derives G (fact (f 3) (Succ (f 2)) Substitute [Zero;f 11;f 9;a]))
 (HA:derives G (fact (f 3) (Succ (f 2)) Scope [f 7;a]))
 (HP:derives G (ArithmeticStandardProgram.fact (f 2) (f 6) (f 7) (f 12) j a)) : derives G (answer f a).
Proof.
 apply and_intro;[exact HS|apply and_intro;[exact HA|]].
 eapply (ArithmeticElementaryReadbackForward.construct G (forward f a j)).
 - unfold ArithmeticElementaryReadbackForwardSyntax.inputs.
   apply and_intro;[exact (common G f HI)|].
   apply and_intro;[exact (source_readback G f HI)|apply and_intro;[exact HA|exact HP]].
 - exact (destination_models G f HI).
Defined.
Definition from_counted G f a l (HI:derives G (inputs f))
 (HS:derives G (fact (f 3) (Succ (f 2)) Substitute [Zero;f 11;f 9;a]))
 (HA:derives G (fact (f 3) (Succ (f 2)) Scope [f 7;a]))
 (HP:derives G (ArithmeticReadbackCommonChain.counted (f 2) (f 6) (f 7) (f 12) l a)) : derives G (answer f a).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S HS) as PS;rewrite fact_rename in PS.
 pose proof (renaming _ _ Datatypes.S HA) as PA;rewrite fact_rename in PA.
 unfold ArithmeticReadbackCommonChain.counted in HP;eapply ex_elim;[exact HP|].
 unfold shift_formula;rewrite answer_rename.
 eapply (from_path _ (fun z=>shift_term (f z)) (shift_term a) (Var 0));
 [relax PI|relax PS|relax PA|eapply and_right;apply here].
Defined.
Definition from_point G f j l D A E F J L a bb z0
 (HI:derives G (inputs f))
 (HP:derives G (ArithmeticConstructedSubstitutionSyntax.point (f 0) (f 7) Zero (f 10) (f 11) l (f 8) j (f 9) D A E F J L a bb z0)) :
 derives G (output f).
Proof.
 pose proof (original G f HI) as MR.
 pose proof (common G f HI) as MC.
 pose proof (ArithmeticStandardChainSyntax.original G (f 2) (f 2) (f 2) (f 2) (f 3) (f 4) (f 5) (f 6) MC) as MP.
 pose proof (capacity G f HI) as HC.
 pose proof (and_left _ _ _ HC) as BW.
 pose proof (and_left _ _ _ (and_right _ _ _ HC)) as BC.
 pose proof (ArithmeticScopeCarrier.carrier_bound G _ (f 2) BC) as BD.
 assert (WZ:derives G (Le (f 0) (f 2))) by (eapply transitive;[exact BW|exact BD]).
 pose proof (and_left _ _ _ HP) as MD.
 pose proof HP as HSa;do 6 apply and_right in HSa;apply and_left in HSa.
 pose proof HP as HSb;do 7 apply and_right in HSb;apply and_left in HSb.
 pose proof (ArithmeticModelCarrier.original_fact G (ArithmeticCountedModelBounds.sub (f 0)) (f 2) D (f 3) Substitute [Zero;(f 10);(f 8);a] BD MD MP HSa) as HA.
 pose proof (ArithmeticModelCarrier.original_fact G (ArithmeticCountedModelBounds.sub (f 0)) (f 2) D (f 3) Substitute [Zero;(f 11);(f 9);bb] BD MD MP HSb) as HB.
 pose proof (ArithmeticSubstitutionFunctionality.substitution_unique G (f 2) (f 3) Zero (f 10) (f 8) a (f 12) MP HA (source_substitution G f HI)) as EQ.
 pose proof (ArithmeticModelCarrier.original_fact G (f 0) (ArithmeticCountedModelBounds.sub (f 0)) (f 1) D Scope [Succ (f 7);(f 9)] BW MR MD (body_scope G f HI)) as SV.
 pose proof (ArithmeticModelCarrier.original_fact G (f 0) (f 2) (f 1) (f 3) Scope [(f 7);(f 11)] WZ MR MP (argument_scope G f HI)) as SZ.
 pose proof (ArithmeticSubstitutionScope.scope_substitute G (ArithmeticCountedModelBounds.sub (f 0)) (f 2) D (f 3) (f 7) Zero (f 11) (f 9) bb BC MD MP (zero G (f 7)) SV SZ HSb) as SB.
 assert (CH:derives G (ArithmeticStandardChainSyntax.chain (ArithmeticCountedModelBounds.common (f 0))
  (ArithmeticCountedModelBounds.normal (f 0)) (ArithmeticCountedModelBounds.path (f 0)) (ArithmeticCountedModelBounds.standard (f 0)) E F J L)).
 { apply and_intro;[pose proof HP as H0;do 2 apply and_right in H0;eapply and_left;exact H0|].
    apply and_intro;[pose proof HP as H0;do 3 apply and_right in H0;eapply and_left;exact H0|].
    apply and_intro;pose proof HP as H0;[do 4 apply and_right in H0|do 5 apply and_right in H0];eapply and_left;exact H0. }
 pose proof HP as CT;do 9 apply and_right in CT.
 pose proof (ArithmeticSubstitutionReadbackSquare.counted_transport G (f 0) E F J L (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) a (f 12) (ArithmeticStandardSubstitutionBudget.charge j z0 l) bb CH MC
  (and_right _ _ _ (and_right _ _ _ HC)) EQ CT) as PATH.
 eapply introduce.
 - apply ArithmeticDiscreteOrder.reflects;exact (field_bound G D (Succ (ArithmeticCountedModelBounds.sub (f 0))) Substitute [Zero;(f 11);(f 9);bb] 3 HSb).
 - exact (from_counted G f bb (ArithmeticStandardSubstitutionBudget.charge j z0 l) HI HB SB PATH).
Defined.
Definition from_package G f j l
 (HI:derives G (inputs f))
 (HP:derives G (ArithmeticConstructedSubstitutionSyntax.package (f 0) (f 7) Zero (f 10) (f 11) l (f 8) j (f 9))) :
 derives G (output f).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 9 (ArithmeticConstructedSubstitutionSyntax.storage (f 0)) G _ HI) as PI;
 unfold ArithmeticQuantifierBlocks.raise in PI;rewrite inputs_rename in PI.
 unfold ArithmeticConstructedSubstitutionSyntax.package in HP.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HP].
 unfold ArithmeticQuantifierBlocks.raise;rewrite output_rename.
 eapply (from_point _ (fun z=>up 9 (f z)));[relax PI|apply here].
Defined.
Definition from_inner G f j d0
 (HI:derives G (inputs f))
 (HP:derives G (ArithmeticReadbackSubstitutionTransport.inner (f 0) (f 7) (f 8) (f 9) (f 10) (f 11) j d0)) :
 derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 unfold ArithmeticReadbackSubstitutionTransport.inner in HP;eapply ex_elim;[exact HP|].
 unfold shift_formula;rewrite output_rename.
 eapply (from_package _ (fun z=>shift_term (f z)));[relax PI|eapply and_right;apply here].
Defined.
Definition complete G f c0 d0
 (HI:derives G (inputs f))
 (HP:derives G (ArithmeticReadbackSubstitutionTransport.result (f 0) (f 7) (f 8) (f 9) (f 10) (f 11) c0 d0)) :
 derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 unfold ArithmeticReadbackSubstitutionTransport.result in HP;eapply ex_elim;[exact HP|].
 unfold shift_formula;rewrite output_rename.
 eapply (from_inner _ (fun z=>shift_term (f z)));[relax PI|eapply and_right;apply here].
Defined.
Definition construct G f N0 H0 S0 c0 d0
 (HI:derives G (inputs f))
 (HM:derives G (ArithmeticStandardChainSyntax.common (f 0) (f 1) N0 H0 S0))
 (HB:derives G (ArithmeticReadbackCommonChain.result (f 0) (f 1) N0 S0 (Succ (f 7)) (f 8) c0 (f 9)))
 (HU:derives G (ArithmeticReadbackCommonChain.result (f 0) (f 1) N0 S0 (f 7) (f 10) d0 (f 11))) :
 derives G (output f).
Proof. eapply complete;[exact HI|].
 exact (ArithmeticReadbackSubstitutionTransport.from_results G (f 0) (f 1) N0 H0 S0 (f 7) (f 8) (f 9) (f 10) (f 11) c0 d0 HM HB HU).
Defined.

Definition sentence:=ArithmeticQuantifierBlocks.alls 24
 (Imp (inputs (fun z=>Var (23-z)))
 (Imp (ArithmeticStandardChainSyntax.common (Var 23) (Var 22) (Var 4) (Var 3) (Var 2))
 (Imp (ArithmeticReadbackCommonChain.result (Var 23) (Var 22) (Var 4) (Var 2) (Succ (Var 16)) (Var 15) (Var 1) (Var 14))
 (Imp (ArithmeticReadbackCommonChain.result (Var 23) (Var 22) (Var 4) (Var 2) (Var 16) (Var 13) (Var 0) (Var 12))
 (output (fun z=>Var (23-z))))))).
Definition closed : derives [] sentence.
Proof. unfold sentence;do 24 apply all_intro;do 4 apply imp_intro.
 eapply (construct _ (fun z=>Var (23-z)) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));repeat first [apply here|apply under]. Defined.
End ArithmeticElementarySubstitutionSquare.
Print Assumptions ArithmeticElementarySubstitutionSquare.closed.
Print Assumptions ArithmeticElementarySubstitutionSquare.from_point.
