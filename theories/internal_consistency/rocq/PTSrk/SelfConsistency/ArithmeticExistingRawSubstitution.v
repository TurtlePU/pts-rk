(** Reuse raw substitution totality in any already supplied original target model with the proved capacity. The existing static model package supplies its four auxiliary tables; its separate output table is hidden and replaced by the supplied actual model. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionSyntax ArithmeticRawSubstitutionStatic ArithmeticRawSubstitutionTotality ArithmeticRawSubstitutionModelSyntax ArithmeticRawStaticModelSyntax ArithmeticRawStaticModels.
Module ArithmeticExistingRawSubstitution.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .
Definition result W U k v t:=BEx W
 (fact (shift_term U) (Succ (shift_term W)) Substitute [shift_term k;shift_term v;shift_term t;Var 0]).
Lemma result_rename W U k v t f : rename_formula f (result W U k v t)=result (rename_term f W) (rename_term f U) (rename_term f k) (rename_term f v) (rename_term f t).
Proof. unfold result,BEx;cbn [rename_formula];rewrite fact_rename;cbn [map rename_term];rewrite !rename_shift;reflexivity. Qed.
Definition introduce G W U k v t z (HF:derives G (fact U (Succ W) Substitute [k;v;t;z])) : derives G (result W U k v t).
Proof.
 apply (ex_intro _ _ z);unfold inst;cbn [subst_formula];rewrite fact_subst;cbn [map subst_term replace_zero];rewrite !instantiate_shift_term.
 apply and_intro;[apply reflects;exact (field_bound G U (Succ W) Substitute [k;v;t;z] 3 HF)|exact HF].
Defined.
Definition of_certificate G P n k v t (HF:derives G (ArithmeticRawSubstitutionSyntax.certificate P n k v t)) :
 derives G (result (ArithmeticRawSubstitutionSetup.target_bound P) (ArithmeticRawSubstitutionSetup.target_table P) k v t).
Proof.
 eapply ex_elim;[exact HF|].
 unfold shift_formula;rewrite result_rename.
 eapply introduce;eapply and_right;eapply and_right;apply here.
Defined.
Definition with_models G B S W U R T D C Z n k v t
 (HM:derives G (model B S (Succ B))) (HU:derives G (model W U (Succ W)))
 (HB:derives G (Le (ArithmeticRawSubstitutionModelSyntax.target B) W))
 (HV:derives G (fact S (Succ B) Scope [n;v]))
 (HT:derives G (fact S (Succ B) Scope [Succ n;t]))
 (HK:derives G (Le k n))
 (HP:derives G (ArithmeticRawStaticModelSyntax.point B W R T D C Z)) :
 derives G (result W U k v t).
Proof.
 assert (HPU:derives G (ArithmeticRawStaticModelSyntax.point B W R T D C U)).
 { apply and_intro;[eapply and_left;exact HP|].
   apply and_intro;[eapply and_left;eapply and_right;exact HP|].
   apply and_intro;[eapply and_left;do 2 eapply and_right;exact HP|].
   apply and_intro;[eapply and_left;do 3 eapply and_right;exact HP|exact HU]. }
 pose proof (ArithmeticRawStaticModels.ready G B S W R T D C U HM HB HPU) as HS.
 pose proof (ArithmeticRawSubstitutionStatic.ready G (ArithmeticRawStaticModelSyntax.instance B S W R T D C U) n v HS HV) as HQ.
 apply (of_certificate G (ArithmeticRawSubstitutionStatic.specialize (ArithmeticRawStaticModelSyntax.instance B S W R T D C U) n v) n k v t);exact (ArithmeticRawSubstitutionTotality.substitute_total G
 (ArithmeticRawSubstitutionStatic.specialize (ArithmeticRawStaticModelSyntax.instance B S W R T D C U) n v) k t HQ HK HT).
Defined.
Definition construct G B S W U n k v t
 (HM:derives G (model B S (Succ B))) (HU:derives G (model W U (Succ W)))
 (HB:derives G (Le (ArithmeticRawSubstitutionModelSyntax.target B) W))
 (HV:derives G (fact S (Succ B) Scope [n;v]))
 (HT:derives G (fact S (Succ B) Scope [Succ n;t]))
 (HK:derives G (Le k n)) :
 derives G (result W U k v t).
Proof.
 pose proof (push 5 (ArithmeticRawStaticModelSyntax.storage B W) G _ HM) as PHM;unfold raise in PHM;rewrite model_rename in PHM;cbn [map rename_term] in PHM;rewrite ?ArithmeticRawSubstitutionModelSyntax.target_rename in PHM.
 pose proof (push 5 (ArithmeticRawStaticModelSyntax.storage B W) G _ HU) as PHU;unfold raise in PHU;rewrite model_rename in PHU;cbn [map rename_term] in PHU;rewrite ?ArithmeticRawSubstitutionModelSyntax.target_rename in PHU.
 pose proof (push 5 (ArithmeticRawStaticModelSyntax.storage B W) G _ HB) as PHB;unfold raise in PHB;cbn [rename_formula] in PHB;cbn [map rename_term] in PHB;rewrite ?ArithmeticRawSubstitutionModelSyntax.target_rename in PHB.
 pose proof (push 5 (ArithmeticRawStaticModelSyntax.storage B W) G _ HV) as PHV;unfold raise in PHV;rewrite fact_rename in PHV;cbn [map rename_term] in PHV;rewrite ?ArithmeticRawSubstitutionModelSyntax.target_rename in PHV.
 pose proof (push 5 (ArithmeticRawStaticModelSyntax.storage B W) G _ HT) as PHT;unfold raise in PHT;rewrite fact_rename in PHT;cbn [map rename_term] in PHT;rewrite ?ArithmeticRawSubstitutionModelSyntax.target_rename in PHT.
 pose proof (push 5 (ArithmeticRawStaticModelSyntax.storage B W) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK;cbn [map rename_term] in PHK;rewrite ?ArithmeticRawSubstitutionModelSyntax.target_rename in PHK.
 pose proof (ArithmeticRawStaticModels.construct G B W) as EX.
 unfold ArithmeticRawStaticModelSyntax.package in EX;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact EX].
 unfold raise;rewrite result_rename.
 eapply with_models;[relax PHM|relax PHU|relax PHB|relax PHV|relax PHT|relax PHK|apply here].
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 8
 (let B:=Var 7 in let S:=Var 6 in let W:=Var 5 in let U:=Var 4 in
 let n:=Var 3 in let k:=Var 2 in let v:=Var 1 in let t:=Var 0 in
 Imp (model B S (Succ B)) (Imp (model W U (Succ W))
 (Imp (Le (ArithmeticRawSubstitutionModelSyntax.target B) W)
 (Imp (fact S (Succ B) Scope [n;v]) (Imp (fact S (Succ B) Scope [Succ n;t])
 (Imp (Le k n) (result W U k v t))))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 8 apply all_intro;do 6 apply imp_intro;eapply construct;
 [apply under,under,under,under,under,here|apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here]. Defined.

End ArithmeticExistingRawSubstitution.
