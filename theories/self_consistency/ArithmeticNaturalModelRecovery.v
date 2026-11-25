(** Recover an original numeral certificate in a model sized by its value.
    The source and target carriers are arbitrary: compare them internally,
    transport to the larger model, and use original numeral injectivity. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticModelCarrier ArithmeticNaturalInjectivity ArithmeticNaturalTotality ArithmeticNumericEnvelopes
 ArithmeticNumericSlack ArithmeticCallBounds ArithmeticCallEnvelope ArithmeticNumericFiniteModel.
Module ArithmeticNaturalModelRecovery.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCallBounds.ArithmeticCallBounds.

Definition cross_injective G B R W T a b n
 (MR:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
 (HA:derives G (fact R (Succ B) Natural [a;n]))
 (HB:derives G (fact T (Succ W) Natural [b;n])) : derives G (Eq a b).
Proof.
 eapply or_elim;[exact (compare G B W)| |].
 - eapply ArithmeticNaturalInjectivity.natural_injective;[relax MT| |relax HB].
   eapply ArithmeticModelCarrier.original_fact;[apply here|relax MR|relax MT|relax HA].
 - eapply ArithmeticNaturalInjectivity.natural_injective;[relax MR|relax HA|].
   eapply ArithmeticModelCarrier.original_fact;[apply forget_successor,here|relax MT|relax MR|relax HB].
Defined.
Definition recover G B R W T a n
 (MR:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
 (HC:derives G (Le (ArithmeticNumericEnvelopes.head_limit n) W))
 (HA:derives G (fact R (Succ B) Natural [a;n])) : derives G (fact T (Succ W) Natural [a;n]).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite model_rename in PR.
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite model_rename in PT.
 pose proof (renaming _ _ Datatypes.S HA) as PA;rewrite fact_rename in PA;cbn [map rename_term] in PA.
 eapply ex_elim;[exact (ArithmeticNaturalTotality.natural_total G W T n MT HC)|].
 unfold shift_formula;rewrite fact_rename;cbn [map rename_term].
 match goal with |-derives ?G _=>
 assert (EQ:derives G (Eq (shift_term a) (Var 0))) by
 (eapply cross_injective;[relax PR|relax PT|relax PA|eapply and_right;eapply and_right;apply here]) end.
 eapply two_equal;[apply symmetry;exact EQ|apply eq_reflexivity|eapply and_right;eapply and_right;apply here].
Defined.
Definition bounded G B R W T a n D
 (MR:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
 (HC:derives G (Le (ArithmeticNumericEnvelopes.head_limit D) W))
 (HA:derives G (fact R (Succ B) Natural [a;n])) (HD:derives G (Le a D)) :
 derives G (fact T (Succ W) Natural [a;n]).
Proof.
 eapply recover;[exact MR|exact MT| |exact HA].
 eapply transitive;[apply ArithmeticNumericEnvelopes.head_monotone|exact HC].
 eapply transitive;[eapply ArithmeticNumericFiniteModel.natural_value_bound;
   [exact MR|eapply and_left;exact HA|eapply and_right;exact HA]|exact HD].
Defined.
End ArithmeticNaturalModelRecovery.
Print Assumptions ArithmeticNaturalModelRecovery.cross_injective.
Print Assumptions ArithmeticNaturalModelRecovery.recover.
Print Assumptions ArithmeticNaturalModelRecovery.bounded.
