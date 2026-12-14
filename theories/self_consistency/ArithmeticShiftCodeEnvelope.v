(** Original Shift has a code envelope affine in the input exponent.
    This is an actual EA deduction with one bounded term-code induction;
    input scope and fixed numeral capacity are explicit guards. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticRawExponentBudget ArithmeticNaturalCodeEnvelope ArithmeticScopeViews
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticTermNodesPositive ArithmeticFactTransport ArithmeticTreeCodes ArithmeticAdditionOrder.
From PTSrk.SelfConsistency Require Import ArithmeticShiftCodeEnvelopeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticShiftCodeEnvelopeSteps.
Module ArithmeticShiftCodeEnvelope.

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

Import ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Import ArithmeticShiftCodeEnvelopeSyntax.ArithmeticShiftCodeEnvelopeSyntax.
Import ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Import ArithmeticShiftCodeEnvelopeSteps.ArithmeticShiftCodeEnvelopeSteps.
Definition point_step G W T V H K e t n k u s
 (MT:derives G (model W T (Succ W)))
 (MN:derives G (ArithmeticTermNodesProgram.model V H))
 (CN:derives G (Le (ArithmeticNumericEnvelopes.head_limit K) W))
 (HP:derives G (before (property W T V H K e) t))
 (HC:derives G (ArithmeticTermNodesProgram.fact V H t s))
 (HS:derives G (fact T (Succ W) Scope [n;t])) (HF:derives G (fact T (Succ W) Shift [k;t;u]))
 (HK:derives G (Le (Add n s) K)) (HE:derives G (envelope e t)) : derives G (result K e s u).
Proof.
 eapply checker;[|exact MT|eapply and_left;exact HF|eapply and_right;exact HF].
 change (branches [shift_sort;shift_below;shift_above;clause PiNode;clause LamNode;clause AppNode]
 G W T (Succ W) (invoke Shift [k;t;u]) (result K e s u)).
 split;[exact (copy_branch G shift_sort W T K e t k u s [Var 0;unary TSort (Var 1);unary TSort (Var 1)] eq_refl eq_refl HE)|].
 split;[exact (copy_branch G shift_below W T K e t k u s [Var 0;unary TVar (Var 1);unary TVar (Var 1)] eq_refl eq_refl HE)|].
 split;[eapply above_branch;eassumption|].
 split;[eapply node_branch;eassumption|].
 split;[eapply node_branch;eassumption|].
 split;[eapply node_branch;eassumption|exact tt].
Defined.
Definition at_step G W T V H K e t
 (MT:derives G (model W T (Succ W)))
 (MN:derives G (ArithmeticTermNodesProgram.model V H))
 (CN:derives G (Le (ArithmeticNumericEnvelopes.head_limit K) W))
 (HP:derives G (before (property W T V H K e) t)) : derives G (at_code W T V H K e t).
Proof.
 pose proof (push 4 (Add W V) G _ MT) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 4 (Add W V) G _ MN) as PN;unfold raise in PN;rewrite ArithmeticTermNodesProgram.model_rename in PN.
 pose proof (push 4 (Add W V) G _ CN) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite ArithmeticNumericEnvelopes.head_limit_rename in PC.
 pose proof (push 4 (Add W V) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 5 apply imp_intro.
 eapply point_step;[relax PM|relax PN|relax PC|relax PP|apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here].
Defined.
Definition all_envelopes G W T V H K e
 (MT:derives G (model W T (Succ W)))
 (MN:derives G (ArithmeticTermNodesProgram.model V H))
 (CN:derives G (Le (ArithmeticNumericEnvelopes.head_limit K) W))
 : derives G (All (property W T V H K e)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S MT) as PM;rewrite model_rename in PM.
 pose proof (renaming _ _ Datatypes.S MN) as PN;rewrite ArithmeticTermNodesProgram.model_rename in PN.
 pose proof (renaming _ _ Datatypes.S CN) as PC;cbn [rename_formula] in PC;rewrite ArithmeticNumericEnvelopes.head_limit_rename in PC.
 apply all_intro,imp_intro;eapply at_step;[relax PM|relax PN|relax PC|].
 match goal with |-derives ?G _=>refine (eq_rect _ (fun A=>derives G A) _ _ (past_property W T V H K e)) end;apply here.
Defined.
Definition bound G W T V H K e t n k u s
 (MT:derives G (model W T (Succ W)))
 (MN:derives G (ArithmeticTermNodesProgram.model V H))
 (CN:derives G (Le (ArithmeticNumericEnvelopes.head_limit K) W))
 (HC:derives G (ArithmeticTermNodesProgram.fact V H t s))
 (HS:derives G (fact T (Succ W) Scope [n;t])) (HF:derives G (fact T (Succ W) Shift [k;t;u]))
 (HK:derives G (Le (Add n s) K)) (HE:derives G (envelope e t)) : derives G (result K e s u).
Proof.
 pose proof (all_elim G _ t (all_envelopes G W T V H K e MT MN CN)) as D;rewrite property_inst in D.
 exact (use_at G W T V H K e t n k u s D HC HS HF HK HE).
Defined.
Definition bounded G W T V H K e B t n k u s
 (MT:derives G (model W T (Succ W)))
 (MN:derives G (ArithmeticTermNodesProgram.model V H))
 (CN:derives G (Le (ArithmeticNumericEnvelopes.head_limit K) W))
 (HC:derives G (ArithmeticTermNodesProgram.fact V H t s))
 (HS:derives G (fact T (Succ W) Scope [n;t])) (HF:derives G (fact T (Succ W) Shift [k;t;u]))
 (HB:derives G (Le s B)) (HK:derives G (Le (Add n B) K)) (HE:derives G (envelope e t)) : derives G (result K e B u).
Proof.
 eapply enlarge;[apply ArithmeticRawExponentBudget.monotone;exact HB|].
 eapply bound;[exact MT|exact MN|exact CN|exact HC|exact HS|exact HF| |exact HE].
 eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact HB|exact HK].
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 6
 (Imp (model (Var 5) (Var 4) (Succ (Var 5)))
 (Imp (ArithmeticTermNodesProgram.model (Var 3) (Var 2))
 (Imp (Le (ArithmeticNumericEnvelopes.head_limit (Var 1)) (Var 5))
 (All (property (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 6 apply all_intro;do 3 apply imp_intro;apply all_envelopes;[apply under,under,here|apply under,here|apply here]. Defined.
End ArithmeticShiftCodeEnvelope.
Print Assumptions ArithmeticShiftCodeEnvelope.bound.
Print Assumptions ArithmeticShiftCodeEnvelope.bounded.
Print Assumptions ArithmeticShiftCodeEnvelope.universal.
