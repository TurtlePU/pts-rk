(** The four genuine models of a counted Standard chain, allowing distinct carriers. The common carrier is an elementary sum with an explicit extra reserve; it does not assume any semantic preservation property. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticModelTelescope ArithmeticStandardTraceLimits.
Module ArithmeticStandardChainSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticModelTelescope.ArithmeticModelTelescope ArithmeticStandardTraceLimits.ArithmeticStandardTraceLimits.
Definition chain A B C D R N H S:=And (certificate (Original A) R) (And (certificate (Normalized B R A) N) (And (certificate (Head C N B) H) (certificate (Standard D H C) S))).
Definition original G A B C D R N H S (HM:derives G (chain A B C D R N H S)) : derives G (certificate (Original A) R).
Proof. eapply and_left;exact HM. Defined.
Definition normal G A B C D R N H S (HM:derives G (chain A B C D R N H S)) : derives G (certificate (Normalized B R A) N).
Proof. eapply and_left;eapply and_right;exact HM. Defined.
Definition head G A B C D R N H S (HM:derives G (chain A B C D R N H S)) : derives G (certificate (Head C N B) H).
Proof. eapply and_left;eapply and_right;eapply and_right;exact HM. Defined.
Definition standard G A B C D R N H S (HM:derives G (chain A B C D R N H S)) : derives G (certificate (Standard D H C) S).
Proof. eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Lemma chain_rename A B C D R N H S f : rename_formula f (chain A B C D R N H S)=chain (rename_term f A) (rename_term f B) (rename_term f C) (rename_term f D) (rename_term f R) (rename_term f N) (rename_term f H) (rename_term f S).
Proof. unfold chain;cbn [rename_formula];rewrite !certificate_rename;reflexivity. Qed.
Lemma chain_subst A B C D R N H S f : subst_formula f (chain A B C D R N H S)=chain (subst_term f A) (subst_term f B) (subst_term f C) (subst_term f D) (subst_term f R) (subst_term f N) (subst_term f H) (subst_term f S).
Proof. unfold chain;cbn [subst_formula];rewrite !certificate_subst;reflexivity. Qed.
Lemma chain_bounded A B C D R N H S : bounded (chain A B C D R N H S).
Proof. unfold chain;do 3 (apply bounded_and;[apply certificate_bounded|]);apply certificate_bounded. Qed.
Definition common E R N H S:=chain E E E E R N H S.
Lemma common_rename E R N H S f : rename_formula f (common E R N H S)=common (rename_term f E) (rename_term f R) (rename_term f N) (rename_term f H) (rename_term f S).
Proof. apply chain_rename. Qed.
Lemma common_subst E R N H S f : subst_formula f (common E R N H S)=common (subst_term f E) (subst_term f R) (subst_term f N) (subst_term f H) (subst_term f S).
Proof. apply chain_subst. Qed.
Lemma common_bounded E R N H S : bounded (common E R N H S).
Proof. apply chain_bounded. Qed.
Definition covers E A B C D:=And (Le A E) (And (Le B E) (And (Le C E) (Le D E))).
Definition cover_a G E A B C D (HC:derives G (covers E A B C D)) : derives G (Le A E).
Proof. eapply and_left;exact HC. Defined.
Definition cover_b G E A B C D (HC:derives G (covers E A B C D)) : derives G (Le B E).
Proof. eapply and_left;eapply and_right;exact HC. Defined.
Definition cover_c G E A B C D (HC:derives G (covers E A B C D)) : derives G (Le C E).
Proof. eapply and_left;eapply and_right;eapply and_right;exact HC. Defined.
Definition cover_d G E A B C D (HC:derives G (covers E A B C D)) : derives G (Le D E).
Proof. eapply and_right;eapply and_right;eapply and_right;exact HC. Defined.
Definition carrier W A B C D:=Add W (Add A (Add B (Add C D))).
Lemma covers_rename E A B C D f : rename_formula f (covers E A B C D)=covers (rename_term f E) (rename_term f A) (rename_term f B) (rename_term f C) (rename_term f D).
Proof. reflexivity. Qed.
Lemma carrier_rename W A B C D f : rename_term f (carrier W A B C D)=carrier (rename_term f W) (rename_term f A) (rename_term f B) (rename_term f C) (rename_term f D).
Proof. reflexivity. Qed.
Lemma covers_subst E A B C D f : subst_formula f (covers E A B C D)=covers (subst_term f E) (subst_term f A) (subst_term f B) (subst_term f C) (subst_term f D).
Proof. reflexivity. Qed.
Lemma carrier_subst W A B C D f : subst_term f (carrier W A B C D)=carrier (subst_term f W) (subst_term f A) (subst_term f B) (subst_term f C) (subst_term f D).
Proof. reflexivity. Qed.
Definition capacity G W A B C D : derives G (covers (carrier W A B C D) A B C D).
Proof. unfold covers;do 3 (apply and_intro;[unfold carrier;sum_cover|]);unfold carrier;sum_cover. Defined.
Definition extra G W A B C D : derives G (Le W (carrier W A B C D)).
Proof. apply extend_right. Defined.

End ArithmeticStandardChainSyntax.
