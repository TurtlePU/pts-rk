(** Eliminate the unknown normalizing count using one elementary data bound. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticElementaryReadbackForwardSyntax.
Module ArithmeticElementaryReadbackForward.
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

Import ArithmeticElementaryReadbackForwardSyntax.ArithmeticElementaryReadbackForwardSyntax.
Definition readback G f (HI:derives G (inputs f)) : derives G
 (ArithmeticReadbackCommonChain.result (f 0) (f 1) (f 2) (f 4) (f 5) (f 6) (f 7) (f 8)).
Proof. eapply and_left;eapply and_right;exact HI. Defined.
Definition source_scope G f (HI:derives G (inputs f)) : derives G (fact (f 1) (Succ (f 0)) Scope [f 5;f 6]).
Proof. eapply and_left;exact (readback G f HI). Defined.
Definition endpoint_scope G f (HI:derives G (inputs f)) : derives G (fact (f 1) (Succ (f 0)) Scope [f 5;f 8]).
Proof. eapply and_left;eapply and_right;exact (readback G f HI). Defined.
Definition target_scope G f (HI:derives G (inputs f)) : derives G (fact (f 1) (Succ (f 0)) Scope [f 5;f 10]).
Proof. eapply and_left;do 2 eapply and_right;exact HI. Defined.
Definition path G f (HI:derives G (inputs f)) : derives G (ArithmeticStandardProgram.fact (f 0) (f 4) (f 5) (f 6) (f 9) (f 10)).
Proof. do 3 eapply and_right;exact HI. Defined.
Definition ready G f i (HI:derives G (inputs f))
 (HP:derives G (ArithmeticStandardProgram.fact (f 0) (f 4) (f 5) (f 6) i (f 8))) :
 derives G (ArithmeticElementaryForwardSyntax.inputs (parameters f i)).
Proof.
 unfold ArithmeticElementaryForwardSyntax.inputs;apply and_intro;[|exact (source_scope G f HI)].
 unfold ArithmeticForwardState.state;apply and_intro;[eapply and_left;exact HI|].
 apply and_intro;[exact (target_scope G f HI)|].
 apply and_intro;[exact HP|apply and_intro;[exact (path G f HI)|]].
 eapply and_left;do 2 eapply and_right;exact (readback G f HI).
Defined.
Definition fields G f i (HI:derives G (inputs f)) (BI:derives G (Le i (f 7))) :
 derives G (ArithmeticElementaryForwardCapacity.fields (parameters f i) (seed f)).
Proof.
 assert (BW:derives G (Le (f 0) (seed f))) by apply extend_right.
 assert (BC:derives G (Le (f 7) (seed f))) by apply extend_left.
 pose proof (source_scope G f HI) as ST;pose proof (endpoint_scope G f HI) as SV.
 pose proof (target_scope G f HI) as SU;pose proof (path G f HI) as SP.
 assert (BN:derives G (Le (f 5) (f 0))) by
 (apply reflects;exact (field_bound G (f 1) (Succ (f 0)) Scope [f 5;f 6] 0 ST)).
 assert (BT:derives G (Le (f 6) (f 0))) by
 (apply reflects;exact (field_bound G (f 1) (Succ (f 0)) Scope [f 5;f 6] 1 ST)).
 assert (BV:derives G (Le (f 8) (f 0))) by
 (apply reflects;exact (field_bound G (f 1) (Succ (f 0)) Scope [f 5;f 8] 1 SV)).
 assert (BU:derives G (Le (f 10) (f 0))) by
 (apply reflects;exact (field_bound G (f 1) (Succ (f 0)) Scope [f 5;f 10] 1 SU)).
 assert (BJ:derives G (Le (f 9) (f 0))) by
 (apply reflects;exact (field_bound G (f 4) (Succ (f 0)) Context [f 5;f 6;f 9;f 10] 2 SP)).
 unfold ArithmeticElementaryForwardCapacity.fields.
 apply and_intro;[eapply transitive;[exact BN|exact BW]|].
 apply and_intro;[eapply transitive;[exact BT|exact BW]|].
 apply and_intro;[eapply transitive;[exact BI|exact BC]|].
 apply and_intro;[eapply transitive;[exact BV|exact BW]|].
 apply and_intro;eapply transitive;[exact BJ|exact BW|exact BU|exact BW].
Defined.
Definition after_count G f i (HI:derives G (inputs f)) (HD:derives G (destination f))
 (BI:derives G (Le i (f 7)))
 (HP:derives G (ArithmeticStandardProgram.fact (f 0) (f 4) (f 5) (f 6) i (f 8))) : derives G (result f).
Proof.
 eapply (ArithmeticElementaryForwardCapacity.construct G (parameters f i) (seed f)).
 - exact (ready G f i HI HP).
 - exact (fields G f i HI BI).
 - eapply and_left;exact HD.
 - eapply and_left;eapply and_right;exact HD.
 - eapply and_left;do 2 eapply and_right;exact HD.
 - do 3 eapply and_right;exact HD.
Defined.
Definition construct G f (HI:derives G (inputs f)) (HD:derives G (destination f)) : derives G (result f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S HD) as PD;rewrite destination_rename in PD.
 pose proof (readback G f HI) as CT;do 3 apply and_right in CT.
 unfold ArithmeticReadbackCommonChain.counted in CT;eapply ex_elim;[exact CT|].
 unfold shift_formula;rewrite result_rename.
 eapply (after_count _ (fun z=>shift_term (f z)) (Var 0));
 [relax PI|relax PD|eapply and_left;apply here|eapply and_right;apply here].
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 15
 (Imp (inputs (fun z=>Var (14-z)))
 (Imp (destination (fun z=>Var (14-z))) (result (fun z=>Var (14-z))))).
Definition closed : derives [] sentence.
Proof. unfold sentence;do 15 apply all_intro;do 2 apply imp_intro;apply construct;[apply under,here|apply here]. Defined.
End ArithmeticElementaryReadbackForward.
Print Assumptions ArithmeticElementaryReadbackForward.closed.
