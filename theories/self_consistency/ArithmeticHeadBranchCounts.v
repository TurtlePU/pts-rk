(** Actual counted head paths produce child counts that pay the Standard branch budget. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticTermNodesProgram ArithmeticTermNodesBounds ArithmeticScopeConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeArgumentPruning ArithmeticWitnessAssignments ArithmeticBoundedBlockSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticTermNodesViews ArithmeticBoundedTermNodes ArithmeticHeadPathProgram ArithmeticHeadPathZero ArithmeticStandardBranchPotential ArithmeticStandardBranchReserve ArithmeticTermNodesPositive ArithmeticExponentLaws.
Module ArithmeticHeadBranchCounts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticTermNodesProgram.ArithmeticTermNodesProgram ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeArgumentPruning.ArithmeticRelativeArgumentPruning.

Import ArithmeticStandardBranchPotential.ArithmeticStandardBranchPotential.
Definition charge S a j h i r:=Le (Add (Succ (Succ h)) (potential S i r)) (potential S j a).
Definition point C H S a j h i k x y r s:=And
 (ArithmeticTermNodesProgram.fact C H x r) (And (ArithmeticTermNodesProgram.fact C H y s)
 (And (charge S a j h i r) (charge S a j h k s))).
Definition children C H E S a j h i k x y:=exists_block 2 E
 (point (up 2 C) (up 2 H) (up 2 S) (up 2 a) (up 2 j) (up 2 h) (up 2 i) (up 2 k) (up 2 x) (up 2 y) (Var 1) (Var 0)).
Definition mode (positive:bool) h z a:=if positive then Le (Succ Zero) h else And (Eq h Zero) (Eq z a).
Lemma point_rename C H S a j h i k x y r s rho : rename_formula rho (point C H S a j h i k x y r s)=point (rename_term rho C) (rename_term rho H) (rename_term rho S) (rename_term rho a) (rename_term rho j) (rename_term rho h) (rename_term rho i) (rename_term rho k) (rename_term rho x) (rename_term rho y) (rename_term rho r) (rename_term rho s).
Proof. unfold point,charge;cbn [rename_formula];rewrite !ArithmeticTermNodesProgram.fact_rename,!potential_rename;reflexivity. Qed.
Lemma children_rename C H E S a j h i k x y rho : rename_formula rho (children C H E S a j h i k x y)=children (rename_term rho C) (rename_term rho H) (rename_term rho E) (rename_term rho S) (rename_term rho a) (rename_term rho j) (rename_term rho h) (rename_term rho i) (rename_term rho k) (rename_term rho x) (rename_term rho y).
Proof. unfold children;rewrite block_rename,point_rename,!up_rename;reflexivity. Qed.
Lemma point_subst C H S a j h i k x y r s sigma : subst_formula sigma (point C H S a j h i k x y r s)=point (subst_term sigma C) (subst_term sigma H) (subst_term sigma S) (subst_term sigma a) (subst_term sigma j) (subst_term sigma h) (subst_term sigma i) (subst_term sigma k) (subst_term sigma x) (subst_term sigma y) (subst_term sigma r) (subst_term sigma s).
Proof. unfold point,charge;cbn [subst_formula];rewrite !ArithmeticTermNodesProgram.fact_subst,!potential_subst;reflexivity. Qed.
Lemma children_subst C H E S a j h i k x y sigma : subst_formula sigma (children C H E S a j h i k x y)=children (subst_term sigma C) (subst_term sigma H) (subst_term sigma E) (subst_term sigma S) (subst_term sigma a) (subst_term sigma j) (subst_term sigma h) (subst_term sigma i) (subst_term sigma k) (subst_term sigma x) (subst_term sigma y).
Proof. unfold children;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,!lifted_up;reflexivity. Qed.
Lemma mode_rename positive h z a rho : rename_formula rho (mode positive h z a)=
 mode positive (rename_term rho h) (rename_term rho z) (rename_term rho a).
Proof. destruct positive;reflexivity. Qed.
Definition left_count G z r s (EZ:derives G (Eq z (Succ (Add r s)))) (HS:derives G (Le (Succ Zero) s)) : derives G (Le (Succ (Succ r)) z).
Proof. eapply right_equality;[apply symmetry;exact EZ|]. apply successor_monotone.
 eapply left_equality;[apply ArithmeticExponentLaws.addition_one|apply ArithmeticAdditionOrder.right_monotone;exact HS]. Defined.
Definition right_count G z r s (EZ:derives G (Eq z (Succ (Add r s)))) (HR:derives G (Le (Succ Zero) r)) : derives G (Le (Succ (Succ s)) z).
Proof. eapply right_equality;[apply symmetry;exact EZ|]. apply successor_monotone.
 eapply left_equality;[apply ArithmeticStandardBranchPotential.one_left|apply ArithmeticAdditionOrder.left_monotone;exact HR]. Defined.
Definition left_time G h i k j (EJ:derives G (Eq (Add h (Add i k)) j)) : derives G (Le (Add h i) j).
Proof. eapply right_equality;[exact EJ|apply ArithmeticAdditionOrder.right_monotone,extend_right]. Defined.
Definition right_time G h i k j (EJ:derives G (Eq (Add h (Add i k)) j)) : derives G (Le (Add h k) j).
Proof. eapply right_equality;[exact EJ|apply ArithmeticAdditionOrder.right_monotone,extend_left]. Defined.
Definition charge_child G positive S a j h i z r
 (BZ:derives G (Le z S)) (BR:derives G (Le (Succ (Succ r)) z))
 (BI:derives G (Le (Add h i) j)) (PA:derives G (Le (Succ Zero) a)) (HM:derives G (mode positive h z a)) : derives G (charge S a j h i r).
Proof.
 destruct positive.
 - apply ArithmeticStandardBranchReserve.positive_reserve;[exact HM|exact BI|eapply transitive;[do 2 apply forget_successor;exact BR|exact BZ]|exact PA].
 - eapply left_equality;[apply addition_left;do 2 apply successor;apply symmetry;eapply and_left;exact HM|].
   apply ArithmeticStandardBranchReserve.zero_reserve.
   + eapply transitive;[apply extend_left|exact BI].
   + eapply right_equality;[eapply and_right;exact HM|exact BR].
Defined.
Definition from_counts G positive C H E S a j h i k x y z r s
 (MC:derives G (ArithmeticTermNodesProgram.model C H)) (PA:derives G (Le (Succ Zero) a))
 (BZ:derives G (Le z E)) (BE:derives G (Le E S)) (EZ:derives G (Eq z (Succ (Add r s))))
 (FX:derives G (ArithmeticTermNodesProgram.fact C H x r))
 (FY:derives G (ArithmeticTermNodesProgram.fact C H y s))
 (EJ:derives G (Eq (Add h (Add i k)) j))
 (HM:derives G (mode positive h z a)) : derives G (children C H E S a j h i k x y).
Proof.
 pose proof (left_count G z r s EZ (ArithmeticTermNodesPositive.positive G C H y s MC FY)) as BR;
 pose proof (right_count G z r s EZ (ArithmeticTermNodesPositive.positive G C H x r MC FX)) as BS.
 unfold children;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>s|_=>r end)).
 - intros [|[|idx]] Hz;try lia;eapply transitive;[do 2 apply forget_successor;exact BS|exact BZ|do 2 apply forget_successor;exact BR|exact BZ].
 - rewrite point_subst,!assign_up;cbn [subst_term].
   apply and_intro;[exact FX|apply and_intro;[exact FY|apply and_intro]].
   + eapply charge_child;[eapply transitive;[exact BZ|exact BE]|exact BR|eapply left_time;exact EJ|exact PA|exact HM].
   + eapply charge_child;[eapply transitive;[exact BZ|exact BE]|exact BS|eapply right_time;exact EJ|exact PA|exact HM].
Defined.
Definition from_view G positive q C H E S a j h i k x y z
 (MC:derives G (ArithmeticTermNodesProgram.model C H))
 (FZ:derives G (ArithmeticTermNodesProgram.fact C H (binary (tag q) x y) z))
 (PA:derives G (Le (Succ Zero) a))
 (BZ:derives G (Le z E)) (BE:derives G (Le E S)) (EJ:derives G (Eq (Add h (Add i k)) j))
 (HM:derives G (mode positive h z a)) : derives G (children C H E S a j h i k x y).
Proof.
 pose proof (push 2 C G _ MC) as PMC;unfold raise in PMC;rewrite ArithmeticTermNodesProgram.model_rename in PMC.
 pose proof (push 2 C G _ PA) as PPA;unfold raise in PPA;cbn [rename_formula rename_term] in PPA.
 pose proof (push 2 C G _ BE) as PBE;unfold raise in PBE;cbn [rename_formula rename_term] in PBE.
 pose proof (push 2 C G _ BZ) as PBZ;unfold raise in PBZ;cbn [rename_formula rename_term] in PBZ.
 pose proof (push 2 C G _ EJ) as PEJ;unfold raise in PEJ;cbn [rename_formula rename_term] in PEJ.
 pose proof (push 2 C G _ HM) as PHM;unfold raise in PHM;rewrite mode_rename in PHM.
 pose proof (ArithmeticTermNodesViews.node_view G q C H x y z MC FZ) as EX.
 unfold ArithmeticTermNodesViews.view in EX;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact EX].
 unfold raise;rewrite children_rename.
 eapply (from_counts _ positive (up 2 C) (up 2 H) (up 2 E) (up 2 S) (up 2 a) (up 2 j) (up 2 h)
 (up 2 i) (up 2 k) (up 2 x) (up 2 y) (up 2 z) (Var 1) (Var 0));
 [relax PMC|relax PPA|relax PBZ|relax PBE|eapply and_left;apply here|eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here|relax PEJ|relax PHM].
Defined.
Definition positive G q C H E S a j h i k x y
 (MC:derives G (ArithmeticTermNodesProgram.model C H))
 (HB:derives G (ArithmeticBoundedTermNodes.entry C H E (binary (tag q) x y)))
 (BE:derives G (Le E S)) (EJ:derives G (Eq (Add h (Add i k)) j))
 (HH:derives G (Le (Succ Zero) h)) (PA:derives G (Le (Succ Zero) a)) : derives G (children C H E S a j h i k x y).
Proof.
 pose proof (renaming _ _ Datatypes.S PA) as PPA;cbn [rename_formula rename_term] in PPA.
 pose proof (renaming _ _ Datatypes.S BE) as PBE;cbn [rename_formula rename_term] in PBE.
 pose proof (renaming _ _ Datatypes.S MC) as PMC;rewrite ArithmeticTermNodesProgram.model_rename in PMC.
 pose proof (renaming _ _ Datatypes.S EJ) as PEJ;cbn [rename_formula rename_term] in PEJ.
 pose proof (renaming _ _ Datatypes.S HH) as PHH;cbn [rename_formula rename_term] in PHH.
 eapply ex_elim;[exact HB|];unfold shift_formula;rewrite children_rename.
 eapply (from_view _ true q (shift_term C) (shift_term H) (shift_term E) (shift_term S) (shift_term a)
 (shift_term j) (shift_term h) (shift_term i) (shift_term k) (shift_term x) (shift_term y) (Var 0));
 [relax PMC| |relax PPA|eapply and_left;apply here|relax PBE|relax PEJ|relax PHH].
 unfold shift_term;rewrite <-binary_rename;eapply and_right;apply here.
Defined.
Definition construct G q V T m D C H E S a j h i k n t x y
 (MD:derives G (ArithmeticHeadPathProgram.model V T m D))
 (MC:derives G (ArithmeticTermNodesProgram.model C H))
 (HF:derives G (ArithmeticHeadPathProgram.fact V D n t h (binary (tag q) x y)))
 (HT:derives G (ArithmeticTermNodesProgram.fact C H t a))
 (HB:derives G (ArithmeticBoundedTermNodes.entry C H E (binary (tag q) x y)))
 (BA:derives G (Le a E)) (BE:derives G (Le E S)) (EJ:derives G (Eq (Add h (Add i k)) j)) : derives G (children C H E S a j h i k x y).
Proof.
 pose proof (ArithmeticTermNodesPositive.positive G C H t a MC HT) as PA.
 eapply or_elim;[exact (discrete G Zero h (ArithmeticOrderDeductions.zero G h))| |].
 - match goal with |-derives ?A _=>
   assert (ID:derives A (Eq t (binary (tag q) x y))) end.
   { eapply ArithmeticHeadPathZero.identity;[relax MD|].
     eapply ArithmeticFactTransport.transport;[|relax HF].
     split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry,here|split;[apply eq_reflexivity|exact tt]]]]. }
   eapply (from_view _ false q C H E S a j h i k x y a);[relax MC| |relax PA|relax BA|relax BE|relax EJ|apply and_intro;[apply symmetry,here|apply eq_reflexivity]].
   eapply ArithmeticTermNodesBounds.transport;[exact ID|apply eq_reflexivity|relax HT].
 - eapply positive;[relax MC|relax HB|relax BE|relax EJ|apply here|relax PA].
Defined.
End ArithmeticHeadBranchCounts.
Print Assumptions ArithmeticHeadBranchCounts.construct.
