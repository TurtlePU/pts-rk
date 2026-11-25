(** Node counts are invariant under every original Shift clause. *)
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
Module ArithmeticShiftNodesSteps.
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

Definition copy_branch G c W T V H t k u s args
 (EH:head c=invoke Shift args) (EQ:nth 1 args Zero=nth 2 args Zero)
 (HC:derives G (count V H t s)) :
 branch c G W T (Succ W) (invoke Shift [k;t;u]) (count V H u s).
Proof.
 pose proof (push (local_count c) W G _ HC) as PC;unfold raise,count in PC;rewrite ArithmeticTermNodesProgram.fact_rename in PC.
 unfold branch,raise,count;rewrite ArithmeticTermNodesProgram.fact_rename.
 match goal with |-derives ?C _=>pose proof (copied C c T (Succ W) Shift args [k;t;u] 1 2 EH EQ (here _ _)) as E end.
 cbn [nth] in E.
 eapply ArithmeticTermNodesBounds.transport;[exact E|apply eq_reflexivity|relax PC].
Defined.
Definition above_branch G W T V H t k u s
 (MN:derives G (ArithmeticTermNodesProgram.model V H))
 (HC:derives G (count V H t s)) (HQ:derives G (Le (query u s) V)) :
 branch shift_above G W T (Succ W) (invoke Shift [k;t;u]) (count V H u s).
Proof.
 pose proof (push 4 W G _ MN) as PM;unfold raise in PM;rewrite ArithmeticTermNodesProgram.model_rename in PM.
 pose proof (push 4 W G _ HC) as PC;unfold raise,count in PC;rewrite ArithmeticTermNodesProgram.fact_rename in PC.
 pose proof (push 4 W G _ HQ) as PQ;unfold raise,query,ArithmeticTermNodesProgram.query in PQ;cbn [rename_formula] in PQ;rewrite invoke_rename in PQ;cbn [map] in PQ.
 unfold branch;change (derives (matrix shift_above T (Succ W) (invoke Shift [k;t;u])::context 4 W G) (raise 4 (count V H u s))).
 unfold raise,count;rewrite ArithmeticTermNodesProgram.fact_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C shift_above T (Succ W) Shift [Var 0;unary TVar (Var 1);unary TVar (Var 3)] [k;t;u] 1 eq_refl (here _ _)) as EI;
 pose proof (argument C shift_above T (Succ W) Shift [Var 0;unary TVar (Var 1);unary TVar (Var 3)] [k;t;u] 2 eq_refl (here _ _)) as EO;
 assert (NC:derives C (count (up 4 V) (up 4 H) (unary TVar (Var 1)) (up 4 s))) by
 (eapply ArithmeticTermNodesBounds.transport;[apply symmetry;exact EI|apply eq_reflexivity|relax PC]);
 pose proof (ArithmeticTermNodesViews.leaf_count C true (up 4 V) (up 4 H) (Var 1) (up 4 s) (under _ _ _ PM) NC) as ES end.
 eapply ArithmeticTermNodesBounds.transport;[exact EO|apply symmetry;exact ES|].
 eapply (ArithmeticTermNodesProgram.leaf _ _ _ true);[relax PM|].
 eapply left_equality;[apply query_equal;[apply symmetry;exact EO|exact ES]|relax PQ].
Defined.
Definition node_values G W T V H q t a b x y k s i j
 (MN:derives G (ArithmeticTermNodesProgram.model V H))
 (HP:derives G (before (property W T V H) t))
 (DA:derives G (Le (Succ a) t)) (DB:derives G (Le (Succ b) t))
 (FA:derives G (fact T (Succ W) Shift [k;a;x]))
 (FB:derives G (fact T (Succ W) Shift [next q k;b;y]))
 (HQ:derives G (Le (query (binary (tag q) x y) s) V))
 (IP:derives G (ArithmeticTermNodesViews.point V H s a b i j)) :
 derives G (count V H (binary (tag q) x y) s).
Proof.
 pose proof (and_left _ _ _ IP) as ES.
 assert (QB:derives G (Le (query (binary (tag q) x y) (Succ (Add i j))) V)).
 { eapply left_equality;[apply query_equal;[apply eq_reflexivity|exact ES]|exact HQ]. }
 eapply ArithmeticTermNodesBounds.transport;[apply eq_reflexivity|apply symmetry;exact ES|].
 eapply ArithmeticTermNodesProgram.node;[exact MN| | |exact QB].
 - eapply prior;[exact HP|exact DA|eapply and_left;eapply and_right;exact IP|exact FA|].
   eapply transitive;[apply first_query|exact QB].
 - eapply prior;[exact HP|exact DB|eapply and_right;eapply and_right;exact IP|exact FB|].
   eapply transitive;[apply second_query|exact QB].
Defined.
Definition node_result G W T V H q t a b x y k s
 (MN:derives G (ArithmeticTermNodesProgram.model V H))
 (HP:derives G (before (property W T V H) t))
 (DA:derives G (Le (Succ a) t)) (DB:derives G (Le (Succ b) t))
 (FA:derives G (fact T (Succ W) Shift [k;a;x]))
 (FB:derives G (fact T (Succ W) Shift [next q k;b;y]))
 (HQ:derives G (Le (query (binary (tag q) x y) s) V))
 (HC:derives G (count V H (binary (tag q) a b) s)) :
 derives G (count V H (binary (tag q) x y) s).
Proof.
 pose proof (ArithmeticTermNodesViews.node_view G q V H a b s MN HC) as HV.
 pose proof (push 2 V G _ MN) as PMN;unfold raise in PMN;rewrite ArithmeticTermNodesProgram.model_rename in PMN.
 pose proof (push 2 V G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 pose proof (push 2 V G _ DA) as PDA;unfold raise in PDA;cbn [rename_formula rename_term] in PDA.
 pose proof (push 2 V G _ DB) as PDB;unfold raise in PDB;cbn [rename_formula rename_term] in PDB.
 pose proof (push 2 V G _ FA) as PFA;unfold raise in PFA;rewrite fact_rename in PFA.
 pose proof (push 2 V G _ FB) as PFB;unfold raise in PFB;rewrite fact_rename in PFB;cbn [map] in PFB;rewrite next_rename in PFB.
 pose proof (push 2 V G _ HQ) as PHQ;unfold raise in PHQ;unfold query,ArithmeticTermNodesProgram.query in PHQ;cbn [rename_formula] in PHQ;rewrite invoke_rename in PHQ;cbn [map] in PHQ;rewrite binary_rename in PHQ.
 unfold ArithmeticTermNodesViews.view in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise,count;rewrite ArithmeticTermNodesProgram.fact_rename,binary_rename.
 eapply node_values;[relax PMN|relax PHP|relax PDA|relax PDB|relax PFA|relax PFB|relax PHQ|apply here].
Defined.
Definition node_branch G W T V H q t k u s
 (MN:derives G (ArithmeticTermNodesProgram.model V H))
 (HP:derives G (before (property W T V H) t))
 (HC:derives G (count V H t s)) (HQ:derives G (Le (query u s) V)) :
 branch (clause q) G W T (Succ W) (invoke Shift [k;t;u]) (count V H u s).
Proof.
 pose proof (push 5 W G _ MN) as PM;unfold raise in PM;rewrite ArithmeticTermNodesProgram.model_rename in PM.
 pose proof (push 5 W G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 5 W G _ HC) as PC;unfold raise,count in PC;rewrite ArithmeticTermNodesProgram.fact_rename in PC.
 pose proof (push 5 W G _ HQ) as PQ;unfold raise,query,ArithmeticTermNodesProgram.query in PQ;cbn [rename_formula] in PQ;rewrite invoke_rename in PQ;cbn [map] in PQ.
 unfold branch;rewrite local_size;unfold raise,count;rewrite ArithmeticTermNodesProgram.fact_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (clause q) T (Succ W) Shift [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)] [k;t;u] 1 (head_exact q) (here _ _)) as EI;
 pose proof (argument C (clause q) T (Succ W) Shift [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)] [k;t;u] 2 (head_exact q) (here _ _)) as EO;
 pose proof (first_premise C q T (Succ W) (invoke Shift [k;t;u]) (here _ _)) as FA;
 pose proof (second_premise C q T (Succ W) (invoke Shift [k;t;u]) (here _ _)) as FB end.
 rewrite local_size in EI,EO;cbn [nth] in EI,EO.
 eapply ArithmeticTermNodesBounds.transport;[exact EO|apply eq_reflexivity|].
 eapply node_result;[relax PM|relax PP| | |exact FA|exact FB| |].
 - eapply right_equality;[exact EI|apply first_bound].
 - eapply right_equality;[exact EI|apply second_bound].
 - eapply left_equality;[apply query_equal;[apply symmetry;exact EO|apply eq_reflexivity]|relax PQ].
 - eapply ArithmeticTermNodesBounds.transport;[apply symmetry;exact EI|apply eq_reflexivity|relax PC].
Defined.
End ArithmeticShiftNodesSteps.
