(** Construct the base, zero and successor lookup values under alignment,
    retaining both the actual destination lookup and the original value Shift. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticEnvironmentMapProgram ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations ArithmeticEnvironmentAlignmentSetup ArithmeticMappedLookupSyntax ArithmeticMappedLookupConstruction ArithmeticMappedLookup ArithmeticEnvironmentInsertionBounds ArithmeticEnvironmentLookupViews ArithmeticAlignedLookupSyntax.
Module ArithmeticAlignedLookupValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticEnvironmentMapSetup.ArithmeticEnvironmentMapSetup ArithmeticEnvironmentMapOperations.ArithmeticEnvironmentMapOperations ArithmeticEnvironmentAlignmentSetup.ArithmeticEnvironmentAlignmentSetup ArithmeticMappedLookupSyntax.ArithmeticMappedLookupSyntax ArithmeticMappedLookupConstruction.ArithmeticMappedLookupConstruction ArithmeticAlignedLookupSyntax.ArithmeticAlignedLookupSyntax.
Definition positive_zero G i (H:derives G (Le (Succ i) Zero)) : derives G Bot.
Proof. eapply imp_elim;[apply arithmetic,successor_nonzero|eapply forward;[apply arithmetic,order_zero|exact H]]. Defined.
Definition next_index G P E i u (HG:derives G (get P E i u)) : derives G (Le (Succ i) (worker_bound P)).
Proof. exact (ArithmeticEnvironmentInsertionBounds.lookup_successor_bound G (worker_bound P) (worker_table P) E i u HG). Defined.
Definition base_value G P Y U k E F v i u (HM:derives G (conditions P)) (MT:derives G (output_model P Y U))
 (CY:derives G (Le (limit P) Y)) (BF:derives G (Le (binary GExtend F v) (worker_bound P)))
 (HI:derives G (mapped P k E F)) (HG:derives G (get P E i u)) : derives G (result P Y U k Zero (binary GExtend F v) i u).
Proof.
 assert (BP:derives G (Le F (worker_bound P))) by
  (eapply transitive;[apply ArithmeticCallBounds.ArithmeticCallBounds.forget_successor,first_bound|exact BF]).
 pose proof (ArithmeticMappedLookup.lookup_transport G P Y U k E F i u (core G P HM) MT CY BP HI HG) as HV.
 unfold result;apply and_intro;apply imp_intro.
 - apply false_elim;eapply positive_zero;apply here.
 - eapply ArithmeticMappedLookupConstruction.successor_value;[apply under;exact MT|apply under;exact CY|apply under;exact BF|apply under;exact (next_index G P E i u HG)|apply under;exact HV].
Defined.
Definition step_zero_value G P Y U k j E F a b u (HM:derives G (conditions P)) (MT:derives G (output_model P Y U))
 (CY:derives G (Le (limit P) Y)) (BF:derives G (Le (binary GExtend F b) (worker_bound P)))
 (HS:derives G (shifted P k a b)) (HG:derives G (get P (binary GExtend E a) Zero u)) : derives G (result P Y U k (Succ j) (binary GExtend F b) Zero u).
Proof.
 pose proof (ArithmeticEnvironmentLookupViews.zero_value G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) E a u (worker_model G P (core G P HM)) HG) as HE.
 assert (BB:derives G (Le b (worker_bound P))) by
  (eapply transitive;[apply ArithmeticCallBounds.ArithmeticCallBounds.forget_successor,second_bound|exact BF]).
 unfold result;apply and_intro;apply imp_intro.
 - eapply ArithmeticMappedLookupSyntax.input_equal;[apply symmetry;apply under;exact HE|].
   eapply ArithmeticMappedLookupConstruction.zero_value;[apply under;exact MT|apply under;exact CY|apply under;exact BF|apply under;exact BB|apply under;exact HS].
 - apply false_elim;eapply positive_zero;apply here.
Defined.
Definition step_successor_value G P Y U k j E F a b i u (HM:derives G (conditions P)) (MT:derives G (output_model P Y U))
 (CY:derives G (Le (limit P) Y)) (BF:derives G (Le (binary GExtend F b) (worker_bound P)))
 (BJ:derives G (Le j (worker_bound P))) (HP:derives G (at_code P Y U k i))
 (HI:derives G (aligned P j k E F)) (HG:derives G (get P (binary GExtend E a) (Succ i) u)) :
 derives G (result P Y U k (Succ j) (binary GExtend F b) (Succ i) u).
Proof.
 pose proof (ArithmeticEnvironmentLookupViews.successor_view G (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) (worker_table P) (Succ (worker_bound P)) E a i u (worker_model G P (core G P HM)) HG) as HQ.
 assert (BP:derives G (Le F (worker_bound P))) by
  (eapply transitive;[apply ArithmeticCallBounds.ArithmeticCallBounds.forget_successor,first_bound|exact BF]).
 pose proof (use_at G P Y U k i j E F u HP BJ BP HI HQ) as HV.
 pose proof (next_index G P (binary GExtend E a) (Succ i) u HG) as BI.
 unfold result;apply and_intro;apply imp_intro.
 - eapply ArithmeticMappedLookupConstruction.successor_value;[apply under;exact MT|apply under;exact CY|apply under;exact BF| |].
   + apply ArithmeticCallBounds.ArithmeticCallBounds.forget_successor;apply under;exact BI.
   + eapply imp_elim;[eapply and_left;apply under;exact HV|apply reflects,here].
 - eapply ArithmeticMappedLookupConstruction.successor_value;[apply under;exact MT|apply under;exact CY|apply under;exact BF|apply under;exact BI|].
   eapply imp_elim;[eapply and_right;apply under;exact HV|apply reflects,here].
Defined.
End ArithmeticAlignedLookupValues.
Print Assumptions ArithmeticAlignedLookupValues.base_value.
Print Assumptions ArithmeticAlignedLookupValues.step_zero_value.
Print Assumptions ArithmeticAlignedLookupValues.step_successor_value.
