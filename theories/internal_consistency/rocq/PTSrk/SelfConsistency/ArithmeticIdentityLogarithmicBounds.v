(** The existing identity constructor is small relative to an actual source
    environment of the same length. Its double exponential in length becomes
    a single exponential with a fixed polynomial logarithm. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticProductComparison
 ArithmeticExponentLaws ArithmeticTreeCodes ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticShiftEnvelopes
 ArithmeticVariableListBounds ArithmeticEnvironmentLiftBudget ArithmeticEnvironmentLength ArithmeticHereditaryProgram
 ArithmeticHereditaryFacts.
Module ArithmeticIdentityLogarithmicBounds.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticExponentLaws.ArithmeticExponentLaws
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Definition base L:=Add (Mul (Add L L) L) (Mul (Add L L) L).
Definition exponent L:=ArithmeticEnvironmentLiftBudget.power (base L) 16.
Definition logarithm L:=level 6 (exponent L).
Lemma logarithm_rename L f : rename_term f (logarithm L)=logarithm (rename_term f L).
Proof. unfold logarithm;rewrite level_rename;unfold exponent;rewrite ArithmeticEnvironmentLiftBudget.power_rename;reflexivity. Qed.
Lemma logarithm_subst L f : subst_term f (logarithm L)=logarithm (subst_term f L).
Proof. unfold logarithm;rewrite level_subst;unfold exponent;rewrite ArithmeticEnvironmentLiftBudget.power_subst;reflexivity. Qed.
Definition exponent_bound G n L (HN:derives G (Le (Exp n) L)) :
 derives G (Le (ArithmeticVariableListBounds.exponent n n) (exponent L)).
Proof.
 unfold ArithmeticVariableListBounds.exponent,ArithmeticShiftEnvelopes.exponent,
 ArithmeticNumericEnvelopes.ambient,ArithmeticNumericEnvelopes.exponent,exponent.
 eapply left_equality;[apply symmetry,ArithmeticEnvironmentLiftBudget.exponential_power|].
 apply ArithmeticEnvironmentLiftBudget.power_monotone.
 eapply left_equality;[apply symmetry;apply arithmetic,exponent_successor|].
 apply ArithmeticAdditionOrder.monotone;
 (eapply left_equality;[apply symmetry,sum|];
 apply ArithmeticProductComparison.monotone;[|exact HN];
 eapply left_equality;[apply symmetry;apply arithmetic,exponent_successor|];
 apply ArithmeticAdditionOrder.monotone;exact HN).
Defined.
Definition capacity G n L (HN:derives G (Le (Exp n) L)) :
 derives G (Le (ArithmeticVariableListBounds.limit n) (Exp (logarithm L))).
Proof. apply monotone,level_monotone,exponent_bound;exact HN. Defined.
Definition from_environment G B W R T n k E L
 (MW:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (SE:derives G (ArithmeticHereditaryFacts.fact T (Succ W) ArithmeticHereditaryProgram.EnvScope (n::k::E::nil)))
 (HE:derives G (Le E (Exp L))) :
 derives G (Le (ArithmeticVariableListBounds.limit k) (Exp (logarithm L))).
Proof. apply capacity;exact (ArithmeticEnvironmentLength.logarithmic G B W R T n k E L MW SE HE). Defined.
End ArithmeticIdentityLogarithmicBounds.
Print Assumptions ArithmeticIdentityLogarithmicBounds.capacity.
Print Assumptions ArithmeticIdentityLogarithmicBounds.from_environment.
