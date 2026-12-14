(** Complete original-context induction derives raw Context and the exact
    original-source envelope for every accepted bounded-base insertion. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
  ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticBinaryConstructors
  ArithmeticContextInsertionSyntax ArithmeticFiniteComprehension ArithmeticFiniteSets ArithmeticFiniteSetActions.
From PTSrk.SelfConsistency Require Import ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticPairEnvelope ArithmeticCallEnvelope
  ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticPrefixRules ArithmeticContextInsertionBounds ArithmeticInsertionScopeSetup.
From PTSrk.SelfConsistency Require Import ArithmeticStrongInduction ArithmeticDomainDeductions ArithmeticQuantifierBlocks
  ArithmeticInsertionScopeSyntax ArithmeticInsertionScopeSteps.
Module ArithmeticInsertionScope.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFiniteComprehension.ArithmeticFiniteComprehension
  ArithmeticFiniteSets.ArithmeticFiniteSets ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Import ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
  ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticInsertionScopeSetup.ArithmeticInsertionScopeSetup.
Import ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticInsertionScopeSyntax.ArithmeticInsertionScopeSyntax ArithmeticInsertionScopeSteps.ArithmeticInsertionScopeSteps.
Definition point_step G P D n k E (HM:derives G (conditions P))
  (HP:derives G (before (property P) D)) : derives G (point P D n k E).
Proof.
  unfold point at 1;apply imp_intro.
  eapply imp_elim;[eapply (from_insertion _ P D n k E);[apply under;exact HM|apply under;exact HP|apply here]|apply here].
Defined.
Definition at_step G P D (HM:derives G (conditions P))
  (HP:derives G (before (property P) D)) : derives G (at_code P D).
Proof.
  pose proof (push 3 (insert_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push 3 (insert_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  apply ArithmeticBoundedQuantifierBlocks.introduce.
  eapply (point_step _ (up_parameters 3 P));[exact PM|exact PP].
Defined.
Definition all_scoped G P (HM:derives G (conditions P)) : derives G (All (property P)).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
  apply all_intro,imp_intro;eapply at_step;[apply under;exact PM|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P)) end.
  apply here.
Defined.
Definition scoped G P D n k E (HM:derives G (conditions P))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (insert_bound P)) n D k E))
  (HD:derives G (fact (src_table P) (Succ (src_bound P)) Context [n;D])) :
  derives G (result P D n E).
Proof.
  pose proof (all_elim G _ D (all_scoped G P HM)) as H;rewrite property_inst in H.
  exact (use_at G P D n k E H HI HD).
Defined.
End ArithmeticInsertionScope.
Print Assumptions ArithmeticInsertionScope.all_scoped.
Print Assumptions ArithmeticInsertionScope.scoped.
