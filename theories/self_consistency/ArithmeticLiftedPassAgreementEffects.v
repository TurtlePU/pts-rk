(** If two passes actually produce the same lambda and argument, their two
    independent raw substitutions and decoration copies agree. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticOriginalModelExistence ArithmeticModelCarrier ArithmeticSubstitutionFunctionality ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticStampCopyProgram ArithmeticStampCopyAgreementSyntax ArithmeticStampCopyAgreementRows ArithmeticStampCopyUnranked ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticLiftedPassComparisonSyntax ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticLiftedPassAgreementEffects.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticLiftedPassConstructors.ArithmeticLiftedPassConstructors ArithmeticLiftedPassComparisonSyntax.ArithmeticLiftedPassComparisonSyntax.
Local Abbreviation fs:=(nat->term).
Definition valid (p:fs):=And (tables p)(And (ArithmeticCheckerFacts.model (p 3)(p 2)(Succ(p 3)))(ArithmeticStampCopyProgram.model (p 5)(p 2)(Succ(p 3))(p 4))).
Definition observers p:=And (valid p)(valid (other p)).
Lemma valid_ren p f:rename_formula f (valid p)=valid (ren f p).
Proof. unfold valid,tables;cbn [rename_formula];rewrite ArithmeticCheckerFacts.model_rename,ArithmeticStampCopyProgram.model_rename,ArithmeticLiftedPassProgram.model_ren;reflexivity. Qed.
Lemma observers_ren p f:rename_formula f (observers p)=observers (ren f p).
Proof. unfold observers;cbn [rename_formula];rewrite !valid_ren;reflexivity. Qed.
Local Ltac extract H:=first [exact H|exact (and_left _ _ _ H)|let v:=constr:(and_right _ _ _ H) in extract v].
Definition raw G W R V T u b v w (M:derives G (ArithmeticCheckerFacts.model W R (Succ W)))(N:derives G (ArithmeticCheckerFacts.model V T (Succ V)))
 (A:derives G (ArithmeticCheckerFacts.fact R (Succ W) Substitute [Zero;u;b;v]))(B:derives G (ArithmeticCheckerFacts.fact T (Succ V) Substitute [Zero;u;b;w])):derives G (Eq v w).
Proof.
 pose proof (renaming _ _ S M) as mm;rewrite ArithmeticCheckerFacts.model_rename in mm;pose proof (renaming _ _ S N) as nn;rewrite ArithmeticCheckerFacts.model_rename in nn.
 pose proof (renaming _ _ S A) as aa;rewrite ArithmeticCheckerFacts.fact_rename in aa;pose proof (renaming _ _ S B) as bb;rewrite ArithmeticCheckerFacts.fact_rename in bb.
 pose (Z:=Add W V);eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G Z (Succ Z))|].
 unfold shift_formula;cbn [rename_formula];eapply (ArithmeticSubstitutionFunctionality.substitution_unique _ (shift_term Z)(Var 0) Zero (shift_term u)(shift_term b));[eapply and_right;apply here| |].
 - eapply (ArithmeticModelCarrier.original_fact _ (shift_term W)(shift_term Z));[apply ArithmeticAdditionCancellation.extend_right|apply under;exact mm|eapply and_right;apply here|apply under;exact aa].
 - eapply (ArithmeticModelCarrier.original_fact _ (shift_term V)(shift_term Z));[apply ArithmeticDigitBounds.extend_left|apply under;exact nn|eapply and_right;apply here|apply under;exact bb].
Defined.
Definition configuration (p:fs) a (i:nat):=match i with 4=>p 5|5=>p 4|6=>p 3|7=>p 2|8=>other p 5|9=>other p 4|10=>other p 3|11=>other p 2|_=>a end.
Theorem beta G p (s r:fs) (M:derives G (observers p))(A:derives G (And (actual_copy p s)(beta_op p s)))(B:derives G (And (actual_copy (other p) r)(beta_op (other p) r)))
 (U:derives G (Eq (s 8)(r 8)))(L:derives G (Eq (s 10)(r 10)))(D:derives G (Eq (s 11)(r 11)))(C:derives G (Eq (s 17)(r 17))):derives G (equal (s 12)(s 13)(r 12)(r 13)).
Proof.
 pose proof (and_left _ _ _ M) as mm;pose proof (and_right _ _ _ M) as nn;apply and_intro.
 - eapply (raw G (p 3)(p 2)(other p 3)(other p 2)(s 8)(s 11));[extract mm|extract nn|eapply and_right;exact A|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact B];repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;assumption]].
 - eapply (ArithmeticStampCopyUnranked.agree G (configuration p (s 10)) (s 11)(s 17) Zero);[apply and_intro;[extract mm|apply and_intro;[extract nn|apply and_intro;[extract mm|extract nn]]]|eapply and_left;exact A|eapply ArithmeticFactTransport.transport;[|eapply and_left;exact B];repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;assumption]].
Qed.
End ArithmeticLiftedPassAgreementEffects.
Print Assumptions ArithmeticLiftedPassAgreementEffects.beta.
