(** Construct bounded offset certificates at original sort and variable
    leaves. Added-index numeral codes are constructed inside EA. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDigitBounds ArithmeticFormulaActions
  ArithmeticTreeCodes ArithmeticNumeralDeductions ArithmeticPairDeductions ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticArgumentPruning
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticScopeConstructors ArithmeticOffsetShiftProgram ArithmeticOffsetShiftConstructors ArithmeticNaturalTotality ArithmeticCallBounds ArithmeticNumericEnvelopes ArithmeticAdditionOrder ArithmeticSuccessorDeductions
  ArithmeticOffsetShiftEnvelopes ArithmeticOffsetShiftOutputSyntax ArithmeticOffsetShiftConstructionCarrier.
Module ArithmeticOffsetShiftTotalityLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
  ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticOffsetShiftEnvelopes.ArithmeticOffsetShiftEnvelopes
  ArithmeticOffsetShiftOutputSyntax.ArithmeticOffsetShiftOutputSyntax ArithmeticOffsetShiftConstructionCarrier.ArithmeticOffsetShiftConstructionCarrier.
Definition copy G variable B S W R T d n k a i
 (MS:derives G (model B S (Succ B))) (MR:derives G (model W R (Succ W)))
 (MT:derives G (ArithmeticOffsetShiftProgram.model W R (Succ W) T (Succ W)))
 (HC:derives G (Le (limit B) W)) (HD:derives G (Le d B)) (HK:derives G (Le k n))
 (HN:derives G (fact S (Succ B) Natural [a;i]))
 (HF:derives G (fact S (Succ B) Scope [n;unary (leaf_tag variable) a]))
 (HL:derives G (if variable then Le (Succ i) k else Eq Zero Zero)) :
 derives G (certificate W T d n k (unary (leaf_tag variable) a)).
Proof.
 pose proof (source_envelope G d n (unary (leaf_tag variable) a)) as HU.
 eapply introduce;[exact HU|].
 eapply (ArithmeticOffsetShiftConstructors.copy _ variable);[exact MT|apply reflexive| |exact HL|].
 - exact (lift_fact G B S W R Natural [a;i] HC MS MR HN).
 - exact (head_bound G B S W d n k _ _ HC HD HK HF HU).
Defined.
Definition above_value G B S W R T d n k a i b
 (MT:derives G (ArithmeticOffsetShiftProgram.model W R (Succ W) T (Succ W)))
 (HC:derives G (Le (limit B) W)) (HD:derives G (Le d B)) (HK:derives G (Le k n))
 (HN:derives G (fact R (Succ W) Natural [a;i])) (HF:derives G (fact S (Succ B) Scope [n;unary TVar a]))
 (HI:derives G (Le (Succ i) n)) (HL:derives G (Le k i))
 (HB:derives G (envelope (ArithmeticNumericEnvelopes.ambient (Add i d)) b))
 (HN':derives G (fact R (Succ W) Natural [b;Add i d])) : derives G (certificate W T d n k (unary TVar a)).
Proof.
 assert (HU:derives G (envelope (exponent d n (unary TVar a)) (unary TVar b))).
 - eapply leaf_envelope;[apply ArithmeticAdditionOrder.left_monotone,ArithmeticCallBounds.forget_successor;exact HI| |exact HB].
   eapply transitive;[|apply ArithmeticPairDeductions.tag_bound].
   exact (ArithmeticNumeralDeductions.order 32 1 ltac:(lia) _).
 - eapply introduce;[exact HU|].
   eapply ArithmeticOffsetShiftConstructors.above;[exact MT|apply reflexive|exact HN|exact HN'|exact HL|].
   exact (head_bound G B S W d n k _ _ HC HD HK HF HU).
Defined.
Definition above G B S W R T d n k a i
 (MS:derives G (model B S (Succ B))) (MR:derives G (model W R (Succ W)))
 (MT:derives G (ArithmeticOffsetShiftProgram.model W R (Succ W) T (Succ W)))
 (HC:derives G (Le (limit B) W)) (HD:derives G (Le d B)) (HK:derives G (Le k n))
 (HN:derives G (fact S (Succ B) Natural [a;i])) (HF:derives G (fact S (Succ B) Scope [n;unary TVar a]))
 (HI:derives G (Le (Succ i) n)) (HL:derives G (Le k i)) : derives G (certificate W T d n k (unary TVar a)).
Proof.
 pose proof (lift_fact G B S W R Natural [a;i] HC MS MR HN) as Hnum.
 pose proof (renaming _ _ Datatypes.S MT) as PM;rewrite ArithmeticOffsetShiftProgram.model_rename in PM.
 pose proof (renaming _ _ Datatypes.S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (renaming _ _ Datatypes.S HD) as PD.
 pose proof (renaming _ _ Datatypes.S HK) as PK.
 pose proof (renaming _ _ Datatypes.S HI) as PI.
 pose proof (renaming _ _ Datatypes.S HL) as PL.
 pose proof (renaming _ _ Datatypes.S Hnum) as PN;rewrite fact_rename in PN;cbn [map] in PN.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite fact_rename in PF;cbn [map] in PF;rewrite unary_rename in PF.
 eapply ex_elim.
 - apply (ArithmeticNaturalTotality.natural_total _ W R (Add i d));[exact MR|].
   eapply numeric_capacity;[exact HC|exact HD|exact HF|].
   apply ArithmeticAdditionOrder.left_monotone,ArithmeticCallBounds.forget_successor;exact HI.
 - unfold shift_formula;rewrite certificate_rename,unary_rename.
   eapply above_value;[apply under;exact PM|apply under;exact PC|apply under;exact PD|apply under;exact PK|
     apply under;exact PN|apply under;exact PF|apply under;exact PI|apply under;exact PL|
     eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
Defined.
Definition variable G B S W R T d n k a i
 (MS:derives G (model B S (Succ B))) (MR:derives G (model W R (Succ W)))
 (MT:derives G (ArithmeticOffsetShiftProgram.model W R (Succ W) T (Succ W)))
 (HC:derives G (Le (limit B) W)) (HD:derives G (Le d B)) (HK:derives G (Le k n))
 (HN:derives G (fact S (Succ B) Natural [a;i])) (HF:derives G (fact S (Succ B) Scope [n;unary TVar a]))
 (HI:derives G (Le (Succ i) n)) : derives G (certificate W T d n k (unary TVar a)).
Proof.
 eapply or_elim;[apply (compare G k i)| |].
 - eapply above;[apply under;exact MS|apply under;exact MR|apply under;exact MT|apply under;exact HC|apply under;exact HD|apply under;exact HK|
   apply under;exact HN|apply under;exact HF|apply under;exact HI|apply here].
 - eapply (copy _ true);[apply under;exact MS|apply under;exact MR|apply under;exact MT|apply under;exact HC|apply under;exact HD|apply under;exact HK|
   apply under;exact HN|apply under;exact HF|apply here].
Defined.
End ArithmeticOffsetShiftTotalityLeaves.
Print Assumptions ArithmeticOffsetShiftTotalityLeaves.copy.
Print Assumptions ArithmeticOffsetShiftTotalityLeaves.variable.
