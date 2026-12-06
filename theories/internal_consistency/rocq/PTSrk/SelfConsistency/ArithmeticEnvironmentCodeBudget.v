(** Whole-environment exponents use the existing length and entry-node bound.
    The original Shift envelope supplies each mapped entry. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTreeCodes ArithmeticPairEnvelope ArithmeticCallEnvelope
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNumericEnvelopes ArithmeticRawExponentBudget
 ArithmeticTermNodesProgram ArithmeticBoundedTermNodes ArithmeticShiftCodeEnvelope ArithmeticQuoteSlack.
Module ArithmeticEnvironmentCodeBudget.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.

Definition result B K e l F:=ArithmeticRawExponentBudget.result K e (Add B l) F.
Lemma result_rename B K e l F f : rename_formula f (result B K e l F)=
 result (rename_term f B) (rename_term f K) (rename_term f e) (rename_term f l) (rename_term f F).
Proof. reflexivity. Qed.
Lemma result_subst B K e l F f : subst_formula f (result B K e l F)=
 result (subst_term f B) (subst_term f K) (subst_term f e) (subst_term f l) (subst_term f F).
Proof. reflexivity. Qed.
Definition result_equal G B K e l m E F (HL:derives G (Eq l m)) (HE:derives G (Eq E F))
 (HH:derives G (result B K e l E)) : derives G (result B K e m F).
Proof. eapply ArithmeticRawExponentBudget.result_equal;[apply addition_right;exact HL|exact HE|exact HH]. Defined.
Definition extension G B K e l E u (HE:derives G (result B K e l E))
 (HU:derives G (ArithmeticRawExponentBudget.result K e B u)) :
 derives G (result B K e (Succ l) (binary GExtend E u)).
Proof.
 eapply ArithmeticRawExponentBudget.result_equal;[apply symmetry;apply arithmetic,addition_successor|apply eq_reflexivity|].
 eapply enlarge;[apply ArithmeticRawExponentBudget.binary_step|].
 apply pair_envelope.
 - apply ArithmeticQuoteSlack.literal;[cbn [ArithmeticTreeCodes.tag_number];lia|].
   eapply transitive;[|apply next_increases].
   eapply transitive;[apply ArithmeticQuoteSlack.base_small|apply ArithmeticRawExponentBudget.weight_lower].
 - apply pair_envelope;[exact HE|].
   eapply enlarge;[apply ArithmeticRawExponentBudget.monotone,ArithmeticAdditionCancellation.extend_right|exact HU].
Defined.
Definition shift_entry G W R C H B K e n t u
 (MR:derives G (model W R (Succ W))) (MN:derives G (ArithmeticTermNodesProgram.model C H))
 (CN:derives G (Le (ArithmeticNumericEnvelopes.head_limit K) W))
 (HC:derives G (ArithmeticBoundedTermNodes.entry C H B t))
 (HS:derives G (fact R (Succ W) Scope [n;t])) (HF:derives G (fact R (Succ W) Shift [Zero;t;u]))
 (HK:derives G (Le (Add n B) K)) (HE:derives G (envelope e t)) :
 derives G (ArithmeticRawExponentBudget.result K e B u).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PM;rewrite model_rename in PM.
 pose proof (renaming _ _ Datatypes.S MN) as PN;rewrite ArithmeticTermNodesProgram.model_rename in PN.
 pose proof (renaming _ _ Datatypes.S CN) as PC;cbn [rename_formula] in PC;rewrite ArithmeticNumericEnvelopes.head_limit_rename in PC.
 pose proof (renaming _ _ Datatypes.S HS) as PS;rewrite fact_rename in PS.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite fact_rename in PF.
 pose proof (renaming _ _ Datatypes.S HK) as PK;cbn [rename_formula rename_term] in PK.
 pose proof (renaming _ _ Datatypes.S HE) as PE;rewrite envelope_rename in PE.
 eapply ex_elim;[exact HC|];unfold shift_formula;rewrite ArithmeticRawExponentBudget.result_rename.
 eapply ArithmeticShiftCodeEnvelope.bounded;[relax PM|relax PN|relax PC|eapply and_right;apply here|relax PS|relax PF|eapply and_left;apply here|relax PK|relax PE].
Defined.
Definition fresh G B K e (HB:derives G (Le (Succ Zero) B)) :
 derives G (ArithmeticRawExponentBudget.result K e B (unary TVar (nc 0))).
Proof.
 eapply enlarge;[apply ArithmeticRawExponentBudget.variable_budget;exact HB|].
 apply pair_envelope;apply small_literal;try apply ArithmeticNumericEnvelopes.ambient_small;
 cbn [ArithmeticTreeCodes.tag_number];lia.
Defined.
End ArithmeticEnvironmentCodeBudget.
Print Assumptions ArithmeticEnvironmentCodeBudget.extension.
Print Assumptions ArithmeticEnvironmentCodeBudget.shift_entry.
