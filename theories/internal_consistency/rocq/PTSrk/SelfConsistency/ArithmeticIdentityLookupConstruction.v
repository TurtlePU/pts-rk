(** Actual lookup under an identity, obtained by constructing a scoped-list
    lookup and using the proved identity equation for its output. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryCarrier ArithmeticFactTransport ArithmeticArgumentPruning
  ArithmeticVariableEnvironmentProgram ArithmeticVariableEnvironmentBounds ArithmeticVariableLookup
  ArithmeticEnvironmentLookupShiftConstruction ArithmeticEnvironmentLookupTotalSyntax ArithmeticEnvironmentLookupTotality.
Module ArithmeticIdentityLookupConstruction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryFacts.ArithmeticHereditaryFacts
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticArgumentPruning.ArithmeticArgumentPruning.
Definition get G B W L R T U A n E i a
  (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
  (MT:derives G (model B R (Succ B) T (Succ B)))
  (MU:derives G (model W R (Succ B) U (Succ W)))
  (MA:derives G (ArithmeticVariableEnvironmentProgram.model L R (Succ B) A (Succ L)))
  (BW:derives G (Le B W))
  (CW:derives G (Le (ArithmeticEnvironmentLookupShiftConstruction.limit B) W))
  (CA:derives G (ArithmeticVariableEnvironmentBounds.cover B W L))
  (HZ:derives G (Le (invoke Natural [Zero;Zero]) B))
  (HI:derives G (fact T (Succ B) Identity [n;E]))
  (HS:derives G (fact T (Succ B) EnvScope [n;n;E]))
  (HN:derives G (ArithmeticCheckerFacts.fact R (Succ B) Natural [a;i]))
  (HK:derives G (Le (Succ i) n)) : derives G (fact U (Succ W) EnvGet [E;i;unary TVar a]).
Proof.
  pose proof (ArithmeticHereditaryCarrier.two_model_fact G B W B B R R T U Identity [n;E]
    BW (reflexive G B) MR MR MT MU HI) as HU.
  pose proof (renaming _ _ S MR) as PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
  pose proof (renaming _ _ S MU) as PU;rewrite model_rename in PU.
  pose proof (renaming _ _ S MA) as PA;rewrite ArithmeticVariableEnvironmentProgram.model_rename in PA.
  pose proof (renaming _ _ S CA) as PC;rewrite ArithmeticVariableEnvironmentBounds.cover_rename in PC.
  pose proof (renaming _ _ S HZ) as PZ;cbn [rename_formula] in PZ;rewrite invoke_rename in PZ.
  pose proof (renaming _ _ S HU) as PI;rewrite fact_rename in PI.
  pose proof (renaming _ _ S HN) as PN;rewrite ArithmeticCheckerFacts.fact_rename in PN.
  eapply ex_elim;[exact (ArithmeticEnvironmentLookupTotality.lookup_total G B R (Succ B) T W U E n n i MT MU CW HS HK)|].
  unfold shift_formula;rewrite fact_rename;cbn [map];rewrite unary_rename.
  eapply transport;[|eapply and_right;apply here].
  split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[|exact tt]]].
  eapply ArithmeticVariableLookup.identity_lookup;
    [relax PR|relax PU|relax PA|relax PC|relax PZ|relax PI|eapply and_right;apply here|relax PN].
Defined.
End ArithmeticIdentityLookupConstruction.
Print Assumptions ArithmeticIdentityLookupConstruction.get.
