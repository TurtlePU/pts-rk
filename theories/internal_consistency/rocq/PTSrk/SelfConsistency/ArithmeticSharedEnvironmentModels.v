(** Both programs expose exactly the same environment clauses. Boolean indexing chooses an existing model; it adds no graph, semantic assumption or primitive. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawReplacementProgram ArithmeticRawReplacementConstructors ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors ArithmeticRelativeHornCases.
Module ArithmeticSharedEnvironmentModels.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawReplacementProgram.ArithmeticRawReplacementProgram ArithmeticRelativeHornCases.ArithmeticRelativeHornCases.
Definition model (old:bool) W R d T:=
 if old then ArithmeticHereditaryFacts.model W R d T (Succ W)
 else ArithmeticRawReplacementProgram.model W R d T (Succ W).
Lemma model_rename old W R d T f : rename_formula f (model old W R d T)=
 model old (rename_term f W) (rename_term f R) (rename_term f d) (rename_term f T).
Proof. destruct old;unfold model;[apply ArithmeticHereditaryFacts.model_rename|apply ArithmeticRawReplacementProgram.model_rename]. Qed.
Definition get_cases G old W R d T E i v A
 (D:branches (selected Get) G W R d T (Succ W) (query Get [E;i;v]) A)
 (HM:derives G (model old W R d T)) (HF:derives G (fact T (Succ W) Get [E;i;v])) : derives G A.
Proof. destruct old;[exact (ArithmeticHereditaryFacts.cases G ArithmeticHereditaryProgram.EnvGet W R d T (Succ W) [E;i;v] A D HM HF)|exact (ArithmeticRawReplacementProgram.cases G Get W R d T (Succ W) [E;i;v] A D HM HF)]. Defined.
Definition map_cases G old W R d T E F A
 (D:branches (selected Map) G W R d T (Succ W) (query Map [E;F]) A)
 (HM:derives G (model old W R d T)) (HF:derives G (fact T (Succ W) Map [E;F])) : derives G A.
Proof. destruct old;[exact (ArithmeticHereditaryFacts.cases G ArithmeticHereditaryProgram.EnvShift W R d T (Succ W) [E;F] A D HM HF)|exact (ArithmeticRawReplacementProgram.cases G Map W R d T (Succ W) [E;F] A D HM HF)]. Defined.
Definition get_zero G old W R d T E v (HM:derives G (model old W R d T))
 (HW:derives G (Le (query Get [binary GExtend E v;Zero;v]) W)) : derives G (fact T (Succ W) Get [binary GExtend E v;Zero;v]).
Proof. destruct old;[eapply ArithmeticHereditaryConstructors.get_zero|eapply ArithmeticRawReplacementConstructors.get_zero];eassumption. Defined.
Definition get_successor G old W R d T E u i v (HM:derives G (model old W R d T))
 (HP0:derives G (fact T (Succ W) Get [E;i;v]))
 (HW:derives G (Le (query Get [binary GExtend E u;Succ i;v]) W)) : derives G (fact T (Succ W) Get [binary GExtend E u;Succ i;v]).
Proof. destruct old;[eapply ArithmeticHereditaryConstructors.get_successor|eapply ArithmeticRawReplacementConstructors.get_successor];eassumption. Defined.
Definition shift_empty G old W R d T  (HM:derives G (model old W R d T))
 (HW:derives G (Le (query Map [atom GEmpty;atom GEmpty]) W)) : derives G (fact T (Succ W) Map [atom GEmpty;atom GEmpty]).
Proof. destruct old;[eapply ArithmeticHereditaryConstructors.shift_empty|eapply ArithmeticRawReplacementConstructors.shift_empty];eassumption. Defined.
Definition shift_extension G old W R d T E u F v (HM:derives G (model old W R d T))
 (HP0:derives G (fact T (Succ W) Map [E;F]))
 (HX0:derives G (ArithmeticCheckerFacts.fact R d Shift [Zero;u;v]))
 (HW:derives G (Le (query Map [binary GExtend E u;binary GExtend F v]) W)) : derives G (fact T (Succ W) Map [binary GExtend E u;binary GExtend F v]).
Proof. destruct old;[eapply ArithmeticHereditaryConstructors.shift_extension|eapply ArithmeticRawReplacementConstructors.shift_extension];eassumption. Defined.

End ArithmeticSharedEnvironmentModels.
