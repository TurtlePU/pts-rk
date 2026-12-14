(** A smaller-grade computation, including its genuine beta contractions, yields the exact positive-rank observation required at a binder. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticTreeCodes ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticAdditionOrder ArithmeticStructuralCallBounds
 ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming ArithmeticInductionSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticPrefixRules ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryProgram ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticBoundedDigits ArithmeticRememberedInvariant ArithmeticFiniteSets.
From PTSrk.SelfConsistency Require Import ArithmeticWorkerGradeSyntax ArithmeticHereditaryNormalSetup ArithmeticHereditaryFacts ArithmeticHereditaryCarrier ArithmeticModelCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticWorkerGradeInputs ArithmeticWorkerGradeTransport ArithmeticOrderDifference ArithmeticFactTransport ArithmeticWorkerBodySiblingOrigin ArithmeticHereditaryFunctionality ArithmeticTypedEnvironmentSyntax.
Module ArithmeticWorkerGradeReentry.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticFiniteComprehension.ArithmeticFiniteComprehension
 ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Import ArithmeticWorkerGradeSyntax.ArithmeticWorkerGradeSyntax ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Import ArithmeticWorkerGradeInputs.ArithmeticWorkerGradeInputs.
Definition ceiling_mono G W d e (A:derives G (Le d e)):derives G (Le (ceiling W d) (ceiling W e)).
Proof. apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone;[apply ArithmeticAdditionOrder.left_monotone;exact A|apply reflexive]]. Defined.
Definition smaller G P N d r (S:derives G (setup P N r)) (D:derives G (Le d r)):derives G (setup P N d).
Proof. unfold setup;apply and_intro;[eapply and_left;exact S|apply and_intro;[eapply and_left;eapply and_right;exact S|apply and_intro;[eapply and_left;do 2 eapply and_right;exact S|]]].
 eapply transitive;[apply ceiling_mono;exact D|do 3 eapply and_right;exact S].
Defined.
Definition head_equal G op r q xs (E:derives G (Eq r q)):derives G (Eq (query op (r::xs)) (query op (q::xs))).
Proof. apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|apply ArithmeticCallCongruence.pair_equal;[exact E|apply eq_reflexivity]]. Defined.
Theorem at_least G P N op q r xs (A:ranked op=true) (S:derives G (setup P N r)) (Q:derives G (Le q r))
 (H:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot op) (q::xs))):
 derives G (fact (worker_table N) (Succ (worker_bound N)) (slot op) (r::xs)).
Proof.
 eapply ex_elim;[exact (ArithmeticOrderDifference.total G q r Q)|].
 pose proof (renaming _ _ Datatypes.S S) as S1;rewrite setup_rename in S1;pose proof (renaming _ _ Datatypes.S H) as H1;rewrite fact_rename in H1.
 unfold shift_formula;rewrite fact_rename;cbn [map rename_term] in H1|-*.
 eapply fact_equal;[apply head_equal;eapply ArithmeticEquality.transitivity;[apply ArithmeticAdditionOrder.commutative|apply symmetry;eapply and_right;apply here]|].
 eapply (ArithmeticWorkerGradeTransport.lift _ (rename_parameters Datatypes.S P) (rename_parameters Datatypes.S N) (Var 0) op);[exact A|eapply smaller;[apply under;exact S1|eapply and_left;apply here]|apply under;exact H1].
Qed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Theorem domain G P N S q r n E t u v (K:derives G (setup P N r)) (MS:derives G (conditions S))
 (CS:derives G (Le (syntax_bound N) (syntax_bound S))) (CW:derives G (Le (worker_bound N) (worker_bound S)))
 (R:derives G (Le q r)) (H:derives G (ArithmeticTypedEnvironmentSyntax.replaced P q n E t u))
 (V:derives G (ArithmeticTypedEnvironmentSyntax.replaced S r n E t v)):
 derives G (And (Eq u v) (ArithmeticTypedEnvironmentSyntax.replaced N r n E t v)).
Proof.
 pose proof (at_least G P N Replace q r [n;E;t;u] eq_refl K R H) as D.
 assert (I:derives G (Eq u v)).
 { eapply (ArithmeticHereditaryFunctionality.replace_unique G (ArithmeticWorkerBodySiblingOrigin.frame S));[exact (ArithmeticWorkerBodySiblingOrigin.functional _ S MS)| |exact V].
   eapply (ArithmeticHereditaryCarrier.two_model_fact _ _ _ _ _ _ _ _ _ Replace);[exact CW|exact CS|eapply original_model;get K|exact (original_model _ S MS)|eapply worker_model;get K|exact (worker_model _ S MS)|exact D]. }
 apply and_intro;[exact I|eapply ArithmeticFactTransport.transport;[|exact D];do 4 (split;[apply eq_reflexivity|]);split;[exact I|exact tt]].
Qed.
End ArithmeticWorkerGradeReentry.
Print Assumptions ArithmeticWorkerGradeReentry.at_least.
Print Assumptions ArithmeticWorkerGradeReentry.domain.
