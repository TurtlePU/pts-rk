(** Bound every accepted original numeral code by its value. Construct a
    bounded code in the same finite model and use proved numeral injectivity;
    no standard-model evaluation supplies the inequality. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticPairEnvelope ArithmeticCallEnvelope
 ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticNaturalInjectivity.
Module ArithmeticNaturalCodeEnvelope.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
 ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.

Definition at_value G W R a n (HM:derives G (model W R (Succ W)))
 (HC:derives G (Le (head_limit n) W)) (HF:derives G (fact R (Succ W) Natural [a;n])) :
 derives G (envelope (ambient n) a).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite model_rename in PM;cbn [rename_term] in PM.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite fact_rename in PF;cbn [map rename_term] in PF.
 eapply ex_elim;[exact (ArithmeticNaturalTotality.natural_total G W R n HM HC)|].
 unfold shift_formula;rewrite envelope_rename,ArithmeticNaturalTotality.ambient_rename.
 match goal with |-derives ?G _=>
 assert (EQ:derives G (Eq (shift_term a) (Var 0))) by
 (eapply ArithmeticNaturalInjectivity.natural_injective;[relax PM|relax PF|eapply and_right;eapply and_right;apply here]) end.
 eapply left_equality;[apply addition_left;apply symmetry;exact EQ|eapply and_left;eapply and_right;apply here].
Defined.
Definition bounded G W R a n K (HM:derives G (model W R (Succ W)))
 (HC:derives G (Le (head_limit K) W)) (HF:derives G (fact R (Succ W) Natural [a;n]))
 (HN:derives G (Le n K)) : derives G (envelope (ambient K) a).
Proof.
 eapply enlarge;[apply ArithmeticNumericSlack.ambient_monotone;exact HN|].
 eapply at_value;[exact HM|eapply transitive;[apply head_monotone;exact HN|exact HC]|exact HF].
Defined.
End ArithmeticNaturalCodeEnvelope.
Print Assumptions ArithmeticNaturalCodeEnvelope.bounded.
