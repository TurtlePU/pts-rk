(** Instantiate raw substitution interchange into a supplied fixed
    original model. The completion table and its law are constructed and
    eliminated internally; the conclusion is the literal Substitute fact. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawInterchangeModelSyntax ArithmeticRawInterchangeModels ArithmeticRawInterchangePublicSyntax ArithmeticRawReplacementTotalSetup ArithmeticIteratedEnvironmentSetup.
From PTSrk.SelfConsistency Require Import ArithmeticConstructedRawInterchange ArithmeticModelCarrier ArithmeticRawReplacementTotalSyntax ArithmeticRawReplacementProgram ArithmeticRawInterchangeSyntax.
Module ArithmeticRawInterchangeFixed.

Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawInterchangeModelSyntax.ArithmeticRawInterchangeModelSyntax ArithmeticRawInterchangePublicSyntax.ArithmeticRawInterchangePublicSyntax.
Import ArithmeticRawInterchangeSyntax.ArithmeticRawInterchangeSyntax.
Definition inputs Q A R W V n k E D u t s x a b:=And (ArithmeticRawReplacementTotalSetup.conditions Q) (And (ArithmeticCheckerFacts.model A R (Succ A)) (And (Le A (ArithmeticRawReplacementTotalSetup.source_bound Q)) (And (Le (invoke Scope [A;A]) (ArithmeticRawReplacementTotalSetup.source_bound Q)) (And (ArithmeticRawReplacementTotalSyntax.base_scoped Q n k E) (And (ArithmeticRawReplacementTotalSyntax.source Q k u) (And (ArithmeticCheckerFacts.fact R (Succ A) Scope [Succ k;t]) (And (ArithmeticCheckerFacts.fact R (Succ A) Substitute [Zero;u;t;s]) (And (ArithmeticRawReplacementProgram.fact (ArithmeticRawReplacementTotalSetup.raw_table Q) (Succ (ArithmeticRawReplacementTotalSetup.bound Q)) ArithmeticRawReplacementProgram.Map [E;D]) (And (ArithmeticRawReplacementProgram.fact (ArithmeticRawReplacementTotalSetup.raw_table Q) (Succ (ArithmeticRawReplacementTotalSetup.bound Q)) ArithmeticRawReplacementProgram.Replace [n;E;s;x]) (And (ArithmeticRawReplacementProgram.fact (ArithmeticRawReplacementTotalSetup.raw_table Q) (Succ (ArithmeticRawReplacementTotalSetup.bound Q)) ArithmeticRawReplacementProgram.Replace [Succ n;lifted D;t;a]) (And (ArithmeticRawReplacementProgram.fact (ArithmeticRawReplacementTotalSetup.raw_table Q) (Succ (ArithmeticRawReplacementTotalSetup.bound Q)) ArithmeticRawReplacementProgram.Replace [n;E;u;b]) (And (ArithmeticCheckerFacts.model W V (Succ W)) (Le (ArithmeticRawInterchangeModelSyntax.completion_size Q) W))))))))))))).
Lemma inputs_rename Q A R W V n k E D u t s x a b rho : rename_formula rho (inputs Q A R W V n k E D u t s x a b)=inputs (ArithmeticRawReplacementTotalSetup.rename_parameters rho Q) (rename_term rho A) (rename_term rho R) (rename_term rho W) (rename_term rho V) (rename_term rho n) (rename_term rho k) (rename_term rho E) (rename_term rho D) (rename_term rho u) (rename_term rho t) (rename_term rho s) (rename_term rho x) (rename_term rho a) (rename_term rho b).
Proof. unfold inputs;cbn [rename_formula];rewrite ArithmeticRawReplacementTotalSetup.conditions_rename,
 !ArithmeticCheckerFacts.model_rename,invoke_rename,
 ArithmeticRawReplacementTotalSyntax.base_scoped_rename,ArithmeticRawReplacementTotalSyntax.source_rename,
 !ArithmeticCheckerFacts.fact_rename,!ArithmeticRawReplacementProgram.fact_rename,ArithmeticRawInterchangeModelSyntax.completion_size_rename;
 cbn [map rename_term];rewrite ?lifted_rename,?ArithmeticRawReplacementTotalSetup.bound_rename;reflexivity. Qed.
Definition total_model G Q A R W V n k E D u t s x a b (HI:derives G (inputs Q A R W V n k E D u t s x a b)) : derives G (ArithmeticRawReplacementTotalSetup.conditions Q).
Proof. do 0 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition input_model G Q A R W V n k E D u t s x a b (HI:derives G (inputs Q A R W V n k E D u t s x a b)) : derives G (ArithmeticCheckerFacts.model A R (Succ A)).
Proof. do 1 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition source_cover G Q A R W V n k E D u t s x a b (HI:derives G (inputs Q A R W V n k E D u t s x a b)) : derives G (Le A (ArithmeticRawReplacementTotalSetup.source_bound Q)).
Proof. do 2 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition scope_cover G Q A R W V n k E D u t s x a b (HI:derives G (inputs Q A R W V n k E D u t s x a b)) : derives G (Le (invoke Scope [A;A]) (ArithmeticRawReplacementTotalSetup.source_bound Q)).
Proof. do 3 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition environment_scope G Q A R W V n k E D u t s x a b (HI:derives G (inputs Q A R W V n k E D u t s x a b)) : derives G (ArithmeticRawReplacementTotalSyntax.base_scoped Q n k E).
Proof. do 4 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition argument_scope G Q A R W V n k E D u t s x a b (HI:derives G (inputs Q A R W V n k E D u t s x a b)) : derives G (ArithmeticRawReplacementTotalSyntax.source Q k u).
Proof. do 5 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition body_scope G Q A R W V n k E D u t s x a b (HI:derives G (inputs Q A R W V n k E D u t s x a b)) : derives G (ArithmeticCheckerFacts.fact R (Succ A) Scope [Succ k;t]).
Proof. do 6 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition original_substitution G Q A R W V n k E D u t s x a b (HI:derives G (inputs Q A R W V n k E D u t s x a b)) : derives G (ArithmeticCheckerFacts.fact R (Succ A) Substitute [Zero;u;t;s]).
Proof. do 7 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition shifted_environment G Q A R W V n k E D u t s x a b (HI:derives G (inputs Q A R W V n k E D u t s x a b)) : derives G (ArithmeticRawReplacementProgram.fact (ArithmeticRawReplacementTotalSetup.raw_table Q) (Succ (ArithmeticRawReplacementTotalSetup.bound Q)) ArithmeticRawReplacementProgram.Map [E;D]).
Proof. do 8 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition contractum_replacement G Q A R W V n k E D u t s x a b (HI:derives G (inputs Q A R W V n k E D u t s x a b)) : derives G (ArithmeticRawReplacementProgram.fact (ArithmeticRawReplacementTotalSetup.raw_table Q) (Succ (ArithmeticRawReplacementTotalSetup.bound Q)) ArithmeticRawReplacementProgram.Replace [n;E;s;x]).
Proof. do 9 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition body_replacement G Q A R W V n k E D u t s x a b (HI:derives G (inputs Q A R W V n k E D u t s x a b)) : derives G (ArithmeticRawReplacementProgram.fact (ArithmeticRawReplacementTotalSetup.raw_table Q) (Succ (ArithmeticRawReplacementTotalSetup.bound Q)) ArithmeticRawReplacementProgram.Replace [Succ n;lifted D;t;a]).
Proof. do 10 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition argument_replacement G Q A R W V n k E D u t s x a b (HI:derives G (inputs Q A R W V n k E D u t s x a b)) : derives G (ArithmeticRawReplacementProgram.fact (ArithmeticRawReplacementTotalSetup.raw_table Q) (Succ (ArithmeticRawReplacementTotalSetup.bound Q)) ArithmeticRawReplacementProgram.Replace [n;E;u;b]).
Proof. do 11 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition target_model G Q A R W V n k E D u t s x a b (HI:derives G (inputs Q A R W V n k E D u t s x a b)) : derives G (ArithmeticCheckerFacts.model W V (Succ W)).
Proof. do 12 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition target_capacity G Q A R W V n k E D u t s x a b (HI:derives G (inputs Q A R W V n k E D u t s x a b)) : derives G (Le (ArithmeticRawInterchangeModelSyntax.completion_size Q) W).
Proof. do 13 apply and_right in HI;exact HI. Defined.
Definition after_completion G Q A R W V n k E D u t s x a b U
 (HI:derives G (inputs Q A R W V n k E D u t s x a b))
 (HP:derives G (ArithmeticRawInterchangePublicSyntax.output Q A R U)) :
 derives G (ArithmeticCheckerFacts.fact V (Succ W) Substitute [Zero;b;a;x]).
Proof.
 pose proof (ArithmeticRawInterchangePublicSyntax.use_law G Q A R U n k E D u t s x a b
  (and_right _ _ _ HP)
  (environment_scope G Q A R W V n k E D u t s x a b HI) (argument_scope G Q A R W V n k E D u t s x a b HI)
  (body_scope G Q A R W V n k E D u t s x a b HI) (original_substitution G Q A R W V n k E D u t s x a b HI)
  (shifted_environment G Q A R W V n k E D u t s x a b HI) (contractum_replacement G Q A R W V n k E D u t s x a b HI)
  (body_replacement G Q A R W V n k E D u t s x a b HI) (argument_replacement G Q A R W V n k E D u t s x a b HI)) as HS.
 exact (ArithmeticModelCarrier.original_fact G (ArithmeticRawInterchangeModelSyntax.completion_size Q) W U V
  Substitute [Zero;b;a;x] (target_capacity G Q A R W V n k E D u t s x a b HI) (and_left _ _ _ HP) (target_model G Q A R W V n k E D u t s x a b HI) HS).
Defined.
Definition construct G Q A R W V n k E D u t s x a b (HI:derives G (inputs Q A R W V n k E D u t s x a b)) :
 derives G (ArithmeticCheckerFacts.fact V (Succ W) Substitute [Zero;b;a;x]).
Proof.
 pose proof (ArithmeticConstructedRawInterchange.construct G Q A R (total_model G Q A R W V n k E D u t s x a b HI)
  (input_model G Q A R W V n k E D u t s x a b HI) (source_cover G Q A R W V n k E D u t s x a b HI) (scope_cover G Q A R W V n k E D u t s x a b HI)) as EX.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 unfold ArithmeticRawInterchangePublicSyntax.package in EX;eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite ArithmeticCheckerFacts.fact_rename.
 eapply after_completion;[relax PI|eapply and_right;apply here].
Defined.
End ArithmeticRawInterchangeFixed.
Print Assumptions ArithmeticRawInterchangeFixed.construct.
