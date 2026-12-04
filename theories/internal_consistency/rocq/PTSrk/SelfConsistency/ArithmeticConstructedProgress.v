(** Construct the three genuine least models required by normal-order progress inside EA. The public universal deduction assumes only three original source models, an accepted Standard path and its existing normal target, and retains all output certificates and exact count decrement. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticConstructedProgressSyntax ArithmeticStandardProgress ArithmeticStandardProgressSetup ArithmeticStandardProgressBounds ArithmeticStandardProgram ArithmeticHeadPathProgram ArithmeticNormalStepProgram ArithmeticFiniteSetActions.
Module ArithmeticConstructedProgress.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticConstructedProgressSyntax.ArithmeticConstructedProgressSyntax ArithmeticStandardProgressBounds.ArithmeticStandardProgressBounds.

Definition finish G B R m N H S n t j u K D Q
 (HI:derives G (inputs B R m N H S n t j u))
 (BK:derives G (Le K (storage B))) (MK:derives G (ArithmeticHeadPathProgram.model (limit B) N (Succ B) K))
 (BD:derives G (Le D (storage B))) (MD:derives G (ArithmeticStandardProgram.model (limit B) K (Succ (limit B)) D))
 (BQ:derives G (Le Q (storage B))) (MQ:derives G (ArithmeticNormalStepProgram.model (limit B) N (Succ B) Q)) :
 derives G (package B N n t j u).
Proof.
 eapply introduce;[exact BK|exact BD|exact BQ|].
 unfold point;apply and_intro;[exact MK|apply and_intro;[exact MD|apply and_intro;[exact MQ|]]].
 eapply ArithmeticStandardProgress.progress;[|exact (source G B R m N H S n t j u HI)|exact (normal_target G B R m N H S n t j u HI)].
 unfold ArithmeticStandardProgressSetup.models.
 apply and_intro;[exact (normal_model G B R m N H S n t j u HI)|].
 apply and_intro;[exact (head_model G B R m N H S n t j u HI)|].
 apply and_intro;[exact (standard_model G B R m N H S n t j u HI)|].
 apply and_intro;[exact MK|apply and_intro;[exact MD|exact MQ]].
Defined.
Definition with_standard G B R m N H S n t j u K D
 (HI:derives G (inputs B R m N H S n t j u))
 (BK:derives G (Le K (storage B))) (MK:derives G (ArithmeticHeadPathProgram.model (limit B) N (Succ B) K))
 (BD:derives G (Le D (storage B))) (MD:derives G (ArithmeticStandardProgram.model (limit B) K (Succ (limit B)) D))
 : derives G (package B N n t j u).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S BK) as PBK;cbn [rename_formula] in PBK;rewrite storage_rename in PBK.
 pose proof (renaming _ _ Datatypes.S MK) as PMK;rewrite ArithmeticHeadPathProgram.model_rename,limit_rename in PMK;cbn [rename_term] in PMK;rewrite ?limit_rename in PMK.
 pose proof (renaming _ _ Datatypes.S BD) as PBD;cbn [rename_formula] in PBD;rewrite storage_rename in PBD.
 pose proof (renaming _ _ Datatypes.S MD) as PMD;rewrite ArithmeticStandardProgram.model_rename,limit_rename in PMD;cbn [rename_term] in PMD;rewrite ?limit_rename in PMD.
 pose proof (ArithmeticNormalStepProgram.exists_model G (limit B) N (Succ B)) as V.
 unfold shift_term in V;rewrite limit_rename in V;cbn [rename_term] in V;rewrite ?limit_rename in V.
 eapply ex_elim;[exact V|];unfold shift_formula;rewrite package_rename.
 eapply (finish _ (shift_term B) (shift_term R) (shift_term m) (shift_term N) (shift_term H) (shift_term S) (shift_term n) (shift_term t) (shift_term j) (shift_term u) (shift_term K) (shift_term D) (Var 0));[apply under;exact PI|apply under;exact PBK|apply under;exact PMK|apply under;exact PBD|apply under;exact PMD| |].
 - match goal with |-derives (?A::?GG) _=>pose proof (and_left _ _ _ (here GG A)) as HB end.
   match type of HB with derives ?C _=>exact (eq_rect _ (fun bound=>derives C (Le (Var 0) bound)) HB _ (storage_rename B Datatypes.S)) end.
 - eapply and_right;apply here.
Defined.
Definition with_head G B R m N H S n t j u K
 (HI:derives G (inputs B R m N H S n t j u))
 (BK:derives G (Le K (storage B))) (MK:derives G (ArithmeticHeadPathProgram.model (limit B) N (Succ B) K))
 : derives G (package B N n t j u).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S BK) as PBK;cbn [rename_formula] in PBK;rewrite storage_rename in PBK.
 pose proof (renaming _ _ Datatypes.S MK) as PMK;rewrite ArithmeticHeadPathProgram.model_rename,limit_rename in PMK;cbn [rename_term] in PMK;rewrite ?limit_rename in PMK.
 pose proof (ArithmeticStandardProgram.exists_model G (limit B) K (Succ (limit B))) as V.
 unfold shift_term in V;rewrite limit_rename in V;cbn [rename_term] in V;rewrite ?limit_rename in V.
 eapply ex_elim;[exact V|];unfold shift_formula;rewrite package_rename.
 eapply (with_standard _ (shift_term B) (shift_term R) (shift_term m) (shift_term N) (shift_term H) (shift_term S) (shift_term n) (shift_term t) (shift_term j) (shift_term u) (shift_term K) (Var 0));[apply under;exact PI|apply under;exact PBK|apply under;exact PMK| |].
 - match goal with |-derives (?A::?GG) _=>pose proof (and_left _ _ _ (here GG A)) as HB end.
   match type of HB with derives ?C _=>exact (eq_rect _ (fun bound=>derives C (Le (Var 0) bound)) HB _ (storage_rename B Datatypes.S)) end.
 - eapply and_right;apply here.
Defined.
Definition transport G B R m N H S n t j u
 (HI:derives G (inputs B R m N H S n t j u))
 : derives G (package B N n t j u).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (ArithmeticHeadPathProgram.exists_model G (limit B) N (Succ B)) as V.
 unfold shift_term in V;rewrite limit_rename in V;cbn [rename_term] in V;rewrite ?limit_rename in V.
 eapply ex_elim;[exact V|];unfold shift_formula;rewrite package_rename.
 eapply (with_head _ (shift_term B) (shift_term R) (shift_term m) (shift_term N) (shift_term H) (shift_term S) (shift_term n) (shift_term t) (shift_term j) (shift_term u) (Var 0));[apply under;exact PI| |].
 - match goal with |-derives (?A::?GG) _=>pose proof (and_left _ _ _ (here GG A)) as HB end.
   match type of HB with derives ?C _=>exact (eq_rect _ (fun bound=>derives C (Le (Var 0) bound)) HB _ (storage_rename B Datatypes.S)) end.
 - eapply and_right;apply here.
Defined.

Definition sentence:=ArithmeticQuantifierBlocks.alls 10
 (Imp (inputs (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0))
 (package (Var 9) (Var 6) (Var 3) (Var 2) (Var 1) (Var 0))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 10 apply all_intro;apply imp_intro;eapply (transport _ (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));apply here. Defined.

End ArithmeticConstructedProgress.
