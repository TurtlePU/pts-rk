(** A single change of rank preserves every actual worker computation at once, including all contracting descendants. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticTreeCodes ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticAdditionOrder ArithmeticStructuralCallBounds
 ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming ArithmeticInductionSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticPrefixRules ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryProgram ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticBoundedDigits ArithmeticRememberedInvariant ArithmeticFiniteSets.
From PTSrk.SelfConsistency Require Import ArithmeticWorkerGradeSyntax ArithmeticHereditaryNormalSetup ArithmeticHereditaryFacts ArithmeticHereditaryCarrier ArithmeticModelCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticWorkerGradeInputs ArithmeticWorkerGradeBranches ArithmeticFiniteRelationInduction ArithmeticFiniteTableInduction ArithmeticRememberedClosure ArithmeticFiniteLeastRelation ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeInstanceSyntax ArithmeticHornClosureLaws ArithmeticMembershipInterpretation.
Module ArithmeticWorkerGradeTransport.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticFiniteComprehension.ArithmeticFiniteComprehension
 ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Import ArithmeticWorkerGradeSyntax.ArithmeticWorkerGradeSyntax ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Import ArithmeticWorkerGradeInputs.ArithmeticWorkerGradeInputs ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFiniteLeastRelation.ArithmeticFiniteLeastRelation ArithmeticMembershipInterpretation.ArithmeticMembershipInterpretation ArithmeticRememberedInvariant.ArithmeticRememberedInvariant
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules.
Definition relation P:=ArithmeticRelativeHornSyntax.operator program (shift_term (worker_bound P)) (shift_term (syntax_table P)) (shift_term (Succ (syntax_bound P))).
Lemma relation_rename P f:ArithmeticPositiveSyntax.rename (lift_rename f) (relation P)=relation (rename_parameters f P).
Proof. unfold relation;rewrite ArithmeticRelativeHornActions.operator_rename;reflexivity. Qed.
Definition invariant P N d:=property (worker_bound P) (worker_bound N) (worker_table N) d.
Lemma invariant_rename P N d f:rename_formula (lift_rename f) (invariant P N d)=invariant (rename_parameters f P) (rename_parameters f N) (rename_term f d).
Proof. unfold invariant;rewrite property_rename;reflexivity. Qed.
Definition candidate_closed G P N d Q (K:derives G (setup P N d)) (H:derives G (candidate (worker_bound P) (worker_table P) (worker_bound N) (worker_table N) d Q)):
 derives G (ArithmeticPositiveClosureSyntax.closed (relation P) Q (Succ (worker_bound P))).
Proof.
 pose proof (renaming _ _ Datatypes.S K) as K1;rewrite setup_rename in K1;pose proof (renaming _ _ Datatypes.S H) as H1;rewrite candidate_rename in H1.
 apply all_intro,imp_intro,imp_intro,imp_intro.
 eapply (ArithmeticRememberedClosure.install _ (relation (rename_parameters Datatypes.S P)) (shift_term (worker_table P))
 (invariant (rename_parameters Datatypes.S P) (rename_parameters Datatypes.S N) (shift_term d)) (shift_term Q) (Succ (shift_term (worker_bound P))) (Var 0)).
 - apply least_closed;do 3 apply under;exact (worker_model _ (rename_parameters Datatypes.S P) (and_left _ _ _ K1)).
 - do 3 apply under;exact H1.
 - apply under,here.
 - rewrite <-ArithmeticHornClosureLaws.instance_formula.
   match goal with |-derives ?J _=>change (derives J (ArithmeticRelativeHornActions.program_at program (shift_term (worker_bound P)) (shift_term (syntax_table P)) (Succ (shift_term (syntax_bound P))) (shift_term Q) (Succ (shift_term (worker_bound P))) (Var 0))) end.
   rewrite ArithmeticRelativeInstanceSyntax.program_self;apply here.
 - unfold invariant;rewrite property_inst;eapply ArithmeticRelativeHornCases.run.
   + eapply (ArithmeticWorkerGradeBranches.all _ (rename_parameters Datatypes.S P) (rename_parameters Datatypes.S N) (shift_term d) (shift_term Q));[do 3 apply under;exact K1|do 3 apply under;exact H1|apply ArithmeticDiscreteOrder.reflects,under,here].
   + rewrite ArithmeticRelativeInstanceSyntax.program_self;apply here.
Defined.
Definition preserve G P N d (K:derives G (setup P N d)):derives G (ArithmeticFiniteTableInduction.table_closed (relation P) (remember (worker_table P) (invariant P N d)) (Succ (worker_bound P))).
Proof.
 pose proof (renaming _ _ Datatypes.S K) as K1;rewrite setup_rename in K1;apply all_intro,imp_intro,imp_intro.
 unfold ArithmeticPositiveActions.insert;rewrite relation_rename.
 eapply (candidate_closed _ (rename_parameters Datatypes.S P) (rename_parameters Datatypes.S N) (shift_term d));[do 2 apply under;exact K1|].
 unfold candidate;match goal with |-derives ?J _=>change (derives J (ArithmeticFiniteSets.realizes (remember (shift_term (worker_table P)) (invariant (rename_parameters Datatypes.S P) (rename_parameters Datatypes.S N) (shift_term d))) (Var 0) (Succ (shift_term (worker_bound P))))) end.
 unfold shift_term;rewrite <-(invariant_rename P N d Datatypes.S);rewrite <-remember_rename;apply here.
Defined.
Theorem lift G P N d op r xs (A:ranked op=true) (K:derives G (setup P N d))
 (H:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot op) (r::xs))):
 derives G (fact (worker_table N) (Succ (worker_bound N)) (slot op) (Add d r::xs)).
Proof.
 assert (I:derives G (ArithmeticFiniteRelationInduction.invariant (remember (worker_table P) (invariant P N d)) (worker_table P) (Succ (worker_bound P)))).
 { eapply (ArithmeticFiniteTableInduction.induction _ (relation P));[apply remember_bounded,at_bounded|exact (worker_model G P (and_left _ _ _ K))|exact (preserve G P N d K)]. }
 pose (x:=query op (r::xs));pose proof (use_row G _ (Succ (worker_bound P)) x I (and_left _ _ _ H)) as D.
 change (derives G (Imp (inst x (membership (worker_table P))) (inst x (remember (worker_table P) (invariant P N d))))) in D.
 rewrite membership_inst,remember_inst in D;pose proof (and_right _ _ _ (imp_elim _ _ _ D (and_right _ _ _ H))) as J;unfold invariant in J;rewrite property_inst in J.
 exact (use G (worker_bound P) (worker_bound N) (worker_table N) d (ArithmeticWorkerGradeSyntax.code op) r (tuple_term xs) J (ArithmeticDiscreteOrder.reflects _ _ _ (and_left _ _ _ H)) (tracked G op A)).
Qed.
End ArithmeticWorkerGradeTransport.
Print Assumptions ArithmeticWorkerGradeTransport.lift.
