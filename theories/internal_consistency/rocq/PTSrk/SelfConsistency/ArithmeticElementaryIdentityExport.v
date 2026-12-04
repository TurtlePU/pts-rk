(** Uniform elementary identity construction in a fixed client carrier.
    Actual identity functionality also recovers scope for any accepted identity. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
  ArithmeticExponentLaws ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticShiftEnvelopes ArithmeticVariableListBounds
  ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticFactTransport
  ArithmeticIdentityEnvironmentSyntax ArithmeticIdentityEnvironmentExport ArithmeticIdentityEnvironmentFunctionality
  ArithmeticElementaryIdentityModels.
Module ArithmeticElementaryIdentityExport.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticPairEnvelope.ArithmeticPairEnvelope
  ArithmeticCallEnvelope.ArithmeticCallEnvelope
  ArithmeticVariableListBounds.ArithmeticVariableListBounds ArithmeticFactTransport.ArithmeticFactTransport.
Definition limit_monotone G n N (HN:derives G (Le n N)) : derives G (Le (limit n) (limit N)).
Proof.
  apply ArithmeticExponentLaws.monotone,level_monotone.
  apply ArithmeticShiftEnvelopes.monotone;[apply successor_monotone|];exact HN.
Defined.
Definition identity_at G N B W R T n
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (CB:derives G (Le (limit N) B)) (CW:derives G (Le (limit N) W))
  (HN:derives G (Le n N)) : derives G (ArithmeticIdentityEnvironmentSyntax.certificate W T n).
Proof.
  eapply (ArithmeticIdentityEnvironmentExport.package_inclusion G (limit n) B W R T n).
  - exact MR.
  - exact MT.
  - eapply transitive;[apply limit_monotone;exact HN|exact CB].
  - eapply transitive;[apply limit_monotone;exact HN|exact CW].
  - apply ArithmeticElementaryIdentityModels.elementary.
Defined.
Definition identity_scope G N B W R T n E
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (CB:derives G (Le (limit N) B)) (CW:derives G (Le (limit N) W))
  (HN:derives G (Le n N))
  (HI:derives G (ArithmeticHereditaryFacts.fact T (Succ W) ArithmeticHereditaryProgram.Identity [n;E])) :
  derives G (ArithmeticHereditaryFacts.fact T (Succ W) ArithmeticHereditaryProgram.EnvScope [n;n;E]).
Proof.
  pose proof (renaming _ _ S MR) as PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (renaming _ _ S MT) as PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (renaming _ _ S HI) as PI;rewrite ArithmeticHereditaryFacts.fact_rename in PI.
  eapply ex_elim;[exact (identity_at G N B W R T n MR MT CB CW HN)|].
  unfold shift_formula;rewrite ArithmeticHereditaryFacts.fact_rename.
  eapply transport;[|eapply and_right;eapply and_right;apply here].
  split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[|exact tt]]].
  eapply ArithmeticIdentityEnvironmentFunctionality.identity_unique;
    [relax PR|relax PT|eapply and_left;eapply and_right;apply here|relax PI].
Defined.
End ArithmeticElementaryIdentityExport.
Print Assumptions ArithmeticElementaryIdentityExport.identity_at.
Print Assumptions ArithmeticElementaryIdentityExport.identity_scope.
