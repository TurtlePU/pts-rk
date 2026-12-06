(** One cutoff choice extends the existing raw renaming induction to equal input/output cutoffs. The old adjacent-cutoff theorem remains a specialization. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalityMode ArithmeticEnvironmentAlignmentLift.
Module ArithmeticRawReplacementRenamingMode.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalityMode.ArithmeticHereditaryNaturalityMode.
Definition cut (same:bool) k:=if same then k else Succ k.
Lemma cut_rename same k f : rename_term f (cut same k)=cut same (rename_term f k).
Proof. destruct same;reflexivity. Qed.
Lemma cut_subst same k s : subst_term s (cut same k)=cut same (subst_term s k).
Proof. destruct same;reflexivity. Qed.
Lemma cut_successor same k : cut same (Succ k)=Succ (cut same k).
Proof. destruct same;reflexivity. Qed.
Definition environment (same mode:bool) P k E F:=if mode then aligned P (cut same k) k E F else mapped P k E F.
Definition input (same mode:bool) P k t s:=if mode then shifted P (cut same k) t s else Eq t s.
Lemma environment_rename same mode P k E F f : rename_formula f (environment same mode P k E F)=
 environment same mode (rename_parameters f P) (rename_term f k) (rename_term f E) (rename_term f F).
Proof. destruct mode;unfold environment;[rewrite aligned_rename,cut_rename|rewrite mapped_rename];reflexivity. Qed.
Lemma environment_subst same mode P k E F s : subst_formula s (environment same mode P k E F)=
 environment same mode (subst_parameters s P) (subst_term s k) (subst_term s E) (subst_term s F).
Proof. destruct mode;unfold environment;[rewrite aligned_subst,cut_subst|rewrite mapped_subst];reflexivity. Qed.
Lemma input_rename same mode P k t s f : rename_formula f (input same mode P k t s)=
 input same mode (rename_parameters f P) (rename_term f k) (rename_term f t) (rename_term f s).
Proof. destruct mode;unfold input;[rewrite shifted_rename,cut_rename|];reflexivity. Qed.
Lemma input_subst same mode P k t s f : subst_formula f (input same mode P k t s)=
 input same mode (subst_parameters f P) (subst_term f k) (subst_term f t) (subst_term f s).
Proof. destruct mode;unfold input;[rewrite shifted_subst,cut_subst|];reflexivity. Qed.
Definition environment_lift G same mode P k E F X Y (HM:derives G (conditions P))
 (BK:derives G (Le (Succ (Succ k)) (worker_bound P)))
 (BX:derives G (Le (lifted X) (worker_bound P))) (BY:derives G (Le (lifted Y) (worker_bound P)))
 (HE:derives G (environment same mode P k E F))
 (HX:derives G (ArithmeticHereditaryFacts.fact (worker_table P) (Succ (worker_bound P)) ArithmeticHereditaryProgram.EnvShift [E;X]))
 (HY:derives G (ArithmeticHereditaryFacts.fact (worker_table P) (Succ (worker_bound P)) ArithmeticHereditaryProgram.EnvShift [F;Y])) :
 derives G (environment same mode P (Succ k) (lifted X) (lifted Y)).
Proof.
 destruct same.
 - destruct mode.
   + eapply (ArithmeticEnvironmentAlignmentLift.lift G (base P));[exact (alignment_conditions G P HM)|apply forget_successor;exact BK|apply forget_successor;exact BK|exact (zero_guard G P HM)|exact BX|exact BY|exact HE|exact HX|exact HY].
   + exact (ArithmeticHereditaryNaturalityMode.environment_lift G false P k E F X Y HM BK BX BY HE HX HY).
 - exact (ArithmeticHereditaryNaturalityMode.environment_lift G mode P k E F X Y HM BK BX BY HE HX HY).
Defined.

End ArithmeticRawReplacementRenamingMode.
