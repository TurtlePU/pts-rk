(** Recover a bounded entry readback from the actual paired extension and original lookup views. Successor lookup reuses the invariant on the strict source tail. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticEnvironmentReadbackLookupSyntax ArithmeticEnvironmentReadbackProgram ArithmeticEnvironmentReadbackView ArithmeticEnvironmentLookupViews ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
Module ArithmeticEnvironmentReadbackLookupValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticEnvironmentReadbackLookupSyntax.ArithmeticEnvironmentReadbackLookupSyntax.
Definition entry_index (step:bool) i:=if step then Succ i else Zero.
Definition entry_source (step:bool) (a u:term):=if step then u else a.
Definition tail_lookup (step:bool) P E i u:=if step then lookup P E i u else Eq Zero Zero.
Lemma entry_index_rename step i f : rename_term f (entry_index step i)=entry_index step (rename_term f i).
Proof. destruct step;reflexivity. Qed.
Lemma entry_source_rename step a u f : rename_term f (entry_source step a u)=entry_source step (rename_term f a) (rename_term f u).
Proof. destruct step;reflexivity. Qed.
Lemma tail_lookup_rename step P E i u f : rename_formula f (tail_lookup step P E i u)=tail_lookup step (rename_parameters f P) (rename_term f E) (rename_term f i) (rename_term f u).
Proof. destruct step;unfold tail_lookup;rewrite ?lookup_rename;reflexivity. Qed.
Definition view P n E a F b H v c:=ArithmeticEnvironmentReadbackView.point (read_table P) (read_width P) (env_table P) (Succ (env_bound P)) n E a F b H v c.
Definition values G step P n E a F b i u v H w c (HM:derives G (conditions P))
 (HP:derives G (at_code P E)) (HT:derives G (tail_lookup step P E i u))
 (HF:derives G (lookup P F (entry_index step i) v))
 (HV:derives G (view P n E a F b H w c)) : derives G (certificate P n b (entry_source step a u) v).
Proof.
 assert (HK:derives G (lookup P (binary GExtend H w) (entry_index step i) v)).
 { eapply transport;[|exact HF];split;[eapply and_left;exact HV|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]. }
 destruct step;cbn [entry_source entry_index tail_lookup] in *.
 - eapply use_at;[exact HP|eapply and_left;eapply and_right;exact HV|exact HT|].
   eapply ArithmeticEnvironmentLookupViews.successor_view;[exact (lookup_model G P HM)|exact HK].
 - eapply introduce;[eapply and_right;eapply and_right;eapply and_right;exact HV|].
   pose proof (ArithmeticEnvironmentLookupViews.zero_value G (get_bound P) (syntax_table P) (syntax_width P) (get_table P) (Succ (get_bound P)) H w v (lookup_model G P HM) HK) as EQ.
   eapply transport;[|eapply and_left;eapply and_right;eapply and_right;exact HV].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact EQ|exact tt]]]].
Defined.
Definition at_extension G step P n E a F b i u v (HM:derives G (conditions P))
 (HP:derives G (at_code P E)) (HT:derives G (tail_lookup step P E i u))
 (HF:derives G (lookup P F (entry_index step i) v))
 (HE:derives G (reads P n (binary GExtend E a) F b)) : derives G (certificate P n b (entry_source step a u) v).
Proof.
 pose proof (ArithmeticEnvironmentReadbackView.extension_view G (env_bound P) (read_table P) (read_width P) (env_table P) n E a F b (environment_model G P HM) HE) as EX.
 pose proof (push 3 (env_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 3 (env_bound P) G _ HP) as PP;unfold raise in PP;rewrite at_rename in PP.
 pose proof (push 3 (env_bound P) G _ HT) as PT;unfold raise in PT;rewrite tail_lookup_rename in PT.
 pose proof (push 3 (env_bound P) G _ HF) as PF;unfold raise in PF;rewrite lookup_rename,entry_index_rename in PF.
 unfold ArithmeticEnvironmentReadbackView.result in EX;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact EX].
 unfold raise;rewrite certificate_rename,entry_source_rename.
 eapply (values _ step (up_parameters 3 P));[relax PM|relax PP|relax PT|relax PF|apply here].
Defined.

End ArithmeticEnvironmentReadbackLookupValues.
