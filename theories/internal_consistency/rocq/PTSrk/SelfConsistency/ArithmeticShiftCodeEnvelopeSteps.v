(** Literal original Shift clauses, with an affine exponent budget. *)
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
Module ArithmeticShiftCodeEnvelopeSteps.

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

Definition copy_branch G c W T K e t k u s args
 (EH:head c=invoke Shift args) (EQ:nth 1 args Zero=nth 2 args Zero)
 (HE:derives G (envelope e t)) :
 branch c G W T (Succ W) (invoke Shift [k;t;u]) (result K e s u).
Proof.
 pose proof (push (local_count c) W G _ HE) as PE;unfold raise in PE;rewrite envelope_rename in PE.
 unfold branch,raise,result;rewrite ArithmeticRawExponentBudget.result_rename.
 match goal with |-derives ?G _=>pose proof (copied G c T (Succ W) Shift args [k;t;u] 1 2 EH EQ (here _ _)) as E end.
 cbn [nth] in E.
 eapply ArithmeticRawExponentBudget.result_equal;[apply eq_reflexivity|exact E|apply ArithmeticRawExponentBudget.input;relax PE].
Defined.
Definition above_branch G W T V H K e t n k u s
 (MT:derives G (model W T (Succ W)))
 (MN:derives G (ArithmeticTermNodesProgram.model V H))
 (CN:derives G (Le (ArithmeticNumericEnvelopes.head_limit K) W))
 (HC:derives G (ArithmeticTermNodesProgram.fact V H t s))
 (HS:derives G (fact T (Succ W) Scope [n;t])) (HK:derives G (Le (Add n s) K)) :
 branch shift_above G W T (Succ W) (invoke Shift [k;t;u]) (result K e s u).
Proof.
 pose proof (push 4 W G _ MT) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 4 W G _ MN) as PN;unfold raise in PN;rewrite ArithmeticTermNodesProgram.model_rename in PN.
 pose proof (push 4 W G _ CN) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite ArithmeticNumericEnvelopes.head_limit_rename in PC.
 pose proof (push 4 W G _ HC) as PH;unfold raise in PH;rewrite ArithmeticTermNodesProgram.fact_rename in PH.
 pose proof (push 4 W G _ HS) as PS;unfold raise in PS;rewrite fact_rename in PS.
 pose proof (push 4 W G _ HK) as PK;unfold raise in PK;cbn [rename_formula rename_term] in PK.
 unfold branch;change (derives (matrix shift_above T (Succ W) (invoke Shift [k;t;u])::context 4 W G) (raise 4 (result K e s u))).
 unfold raise,result;rewrite ArithmeticRawExponentBudget.result_rename.
 match goal with |-derives ?G _=>
 pose proof (argument G shift_above T (Succ W) Shift [Var 0;unary TVar (Var 1);unary TVar (Var 3)] [k;t;u] 1 eq_refl (here _ _)) as EI;
 pose proof (argument G shift_above T (Succ W) Shift [Var 0;unary TVar (Var 1);unary TVar (Var 3)] [k;t;u] 2 eq_refl (here _ _)) as EO;
 pose proof (premise G shift_above T (Succ W) (invoke Shift [k;t;u]) 0 Natural [Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as NI;
 pose proof (premise G shift_above T (Succ W) (invoke Shift [k;t;u]) 1 Natural [Var 3;Succ (Var 2)] ltac:(cbn;lia) eq_refl (here _ _)) as HV end.
 cbn [nth] in EI,EO.
 match goal with |-derives ?G _=>
 assert (SN:derives G (fact (up 4 T) (Succ (up 4 W)) Scope [up 4 n;unary TVar (Var 1)])) by
 (eapply two_equal;[apply eq_reflexivity|apply symmetry;exact EI|relax PS]);
 pose proof (ArithmeticScopeViews.variable_bound G (up 4 W) (up 4 T) (up 4 n) (Var 1) (Var 2) (under _ _ _ PM) SN NI) as HI;
 assert (BN:derives G (Le (up 4 n) (up 4 K))) by (eapply transitive;[apply extend_right|relax PK]) end.
 eapply ArithmeticRawExponentBudget.result_equal;[apply eq_reflexivity|exact EO|].
 eapply enlarge;[apply ArithmeticRawExponentBudget.variable_budget;eapply ArithmeticTermNodesPositive.positive;[relax PN|relax PH]|].
 apply pair_envelope.
 - apply small_literal;[cbn [ArithmeticTreeCodes.tag_number];lia|apply ArithmeticNumericEnvelopes.ambient_small].
 - eapply ArithmeticNaturalCodeEnvelope.bounded;[relax PM|relax PC|exact HV|].
   eapply transitive;[exact HI|exact BN].
Defined.
Definition node_values G W T V H K e q t a b x y n k s i j
 (MT:derives G (model W T (Succ W)))
 (HP:derives G (before (property W T V H K e) t))
 (DA:derives G (Le (Succ a) t)) (DB:derives G (Le (Succ b) t))
 (FA:derives G (fact T (Succ W) Shift [k;a;x]))
 (FB:derives G (fact T (Succ W) Shift [next q k;b;y]))
 (HS:derives G (fact T (Succ W) Scope [n;binary (tag q) a b]))
 (HK:derives G (Le (Add n s) K)) (HE:derives G (envelope e (binary (tag q) a b)))
 (IP:derives G (ArithmeticTermNodesViews.point V H s a b i j)) : derives G (result K e s (binary (tag q) x y)).
Proof.
 pose proof (and_left _ _ _ IP) as ES.
 pose proof (ArithmeticScopeViews.node_children G q W T n a b MT HS) as SC.
 assert (BK:derives G (Le (Add n (Succ (Add i j))) K)) by (eapply left_equality;[apply addition_right;exact ES|exact HK]).
 eapply ArithmeticRawExponentBudget.result_equal;[apply symmetry;exact ES|apply eq_reflexivity|].
 apply ArithmeticRawExponentBudget.binary.
 - eapply prior;[exact HP|exact DA|eapply and_left;eapply and_right;exact IP|eapply and_left;exact SC|exact FA| |].
   + eapply transitive;[apply ArithmeticRawExponentBudget.child_first|exact BK].
   + eapply ArithmeticRawExponentBudget.code_smaller;[apply forget_successor,first_bound|exact HE].
 - eapply prior;[exact HP|exact DB|eapply and_right;eapply and_right;exact IP|eapply and_right;exact SC|exact FB| |].
   + eapply transitive;[apply ArithmeticRawExponentBudget.child_second|exact BK].
   + eapply ArithmeticRawExponentBudget.code_smaller;[apply forget_successor,second_bound|exact HE].
Defined.
Definition node_result G W T V H K e q t a b x y n k s
 (MT:derives G (model W T (Succ W)))
 (MN:derives G (ArithmeticTermNodesProgram.model V H))
 (HP:derives G (before (property W T V H K e) t))
 (DA:derives G (Le (Succ a) t)) (DB:derives G (Le (Succ b) t))
 (FA:derives G (fact T (Succ W) Shift [k;a;x]))
 (FB:derives G (fact T (Succ W) Shift [next q k;b;y]))
 (HS:derives G (fact T (Succ W) Scope [n;binary (tag q) a b]))
 (HK:derives G (Le (Add n s) K)) (HE:derives G (envelope e (binary (tag q) a b)))
 (HC:derives G (ArithmeticTermNodesProgram.fact V H (binary (tag q) a b) s)) :
 derives G (result K e s (binary (tag q) x y)).
Proof.
 pose proof (ArithmeticTermNodesViews.node_view G q V H a b s MN HC) as HV.
 pose proof (push 2 V G _ MT) as PMT;unfold raise in PMT;rewrite model_rename in PMT.
 pose proof (push 2 V G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 pose proof (push 2 V G _ DA) as PDA;unfold raise in PDA;cbn [rename_formula rename_term] in PDA.
 pose proof (push 2 V G _ DB) as PDB;unfold raise in PDB;cbn [rename_formula rename_term] in PDB.
 pose proof (push 2 V G _ FA) as PFA;unfold raise in PFA;rewrite fact_rename in PFA.
 pose proof (push 2 V G _ FB) as PFB;unfold raise in PFB;rewrite fact_rename in PFB;cbn [map] in PFB;rewrite next_rename in PFB.
 pose proof (push 2 V G _ HS) as PHS;unfold raise in PHS;rewrite fact_rename in PHS;cbn [map] in PHS;rewrite binary_rename in PHS.
 pose proof (push 2 V G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula rename_term] in PHK.
 pose proof (push 2 V G _ HE) as PHE;unfold raise in PHE;rewrite envelope_rename,binary_rename in PHE.
 unfold ArithmeticTermNodesViews.view in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise,result;rewrite ArithmeticRawExponentBudget.result_rename,binary_rename.
 eapply node_values;[relax PMT|relax PHP|relax PDA|relax PDB|relax PFA|relax PFB|relax PHS|relax PHK|relax PHE|apply here].
Defined.
Definition node_branch G W T V H K e q t n k u s
 (MT:derives G (model W T (Succ W)))
 (MN:derives G (ArithmeticTermNodesProgram.model V H))
 (HP:derives G (before (property W T V H K e) t))
 (HC:derives G (ArithmeticTermNodesProgram.fact V H t s))
 (HS:derives G (fact T (Succ W) Scope [n;t]))
 (HK:derives G (Le (Add n s) K)) (HE:derives G (envelope e t)) :
 branch (clause q) G W T (Succ W) (invoke Shift [k;t;u]) (result K e s u).
Proof.
 pose proof (push 5 W G _ MT) as PMT;unfold raise in PMT;rewrite model_rename in PMT.
 pose proof (push 5 W G _ MN) as PMN;unfold raise in PMN;rewrite ArithmeticTermNodesProgram.model_rename in PMN.
 pose proof (push 5 W G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 pose proof (push 5 W G _ HC) as PHC;unfold raise in PHC;rewrite ArithmeticTermNodesProgram.fact_rename in PHC.
 pose proof (push 5 W G _ HS) as PHS;unfold raise in PHS;rewrite fact_rename in PHS.
 pose proof (push 5 W G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula rename_term] in PHK.
 pose proof (push 5 W G _ HE) as PHE;unfold raise in PHE;rewrite envelope_rename in PHE.
 unfold branch;rewrite local_size;unfold raise,result;rewrite ArithmeticRawExponentBudget.result_rename.
 match goal with |-derives ?G _=>
 pose proof (argument G (clause q) T (Succ W) Shift [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)] [k;t;u] 1 (head_exact q) (here _ _)) as EI;
 pose proof (argument G (clause q) T (Succ W) Shift [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)] [k;t;u] 2 (head_exact q) (here _ _)) as EO;
 pose proof (first_premise G q T (Succ W) (invoke Shift [k;t;u]) (here _ _)) as FA;
 pose proof (second_premise G q T (Succ W) (invoke Shift [k;t;u]) (here _ _)) as FB end.
 rewrite local_size in EI,EO;cbn [nth] in EI,EO.
 eapply ArithmeticRawExponentBudget.result_equal;[apply eq_reflexivity|exact EO|].
 eapply node_result;[relax PMT|relax PMN|relax PHP| | |exact FA|exact FB| |relax PHK| |].
 - eapply right_equality;[exact EI|apply first_bound].
 - eapply right_equality;[exact EI|apply second_bound].
 - eapply two_equal;[apply eq_reflexivity|apply symmetry;exact EI|relax PHS].
 - eapply left_equality;[apply addition_left;apply symmetry;exact EI|relax PHE].
 - eapply ArithmeticTermNodesBounds.transport;[apply symmetry;exact EI|apply eq_reflexivity|relax PHC].
Defined.
End ArithmeticShiftCodeEnvelopeSteps.
