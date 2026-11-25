(** Embed every greedy pass in one optional superdevelopment. All finite
    checker choices and the substitution witnesses are retained. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCallSyntax
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticInductionSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticCallBounds ArithmeticCallArguments ArithmeticFiniteComprehension ArithmeticFiniteSets
 ArithmeticFiniteSetActions ArithmeticRememberedInvariant ArithmeticArgumentPruning ArithmeticFactTransport
 ArithmeticWorkerBodyParallelProgram ArithmeticMembershipInterpretation ArithmeticFiniteRelationInduction ArithmeticPrefixRules.
From PTSrk.SelfConsistency Require Import ArithmeticNormalReductionInvariant ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornActions ArithmeticRelativeHornArguments ArithmeticNormalViews ArithmeticNormalAtomicView ArithmeticNormalInversion ArithmeticBinaryConstructors ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypedShiftLambda ArithmeticParallelPassObservation ArithmeticHornProofs ArithmeticContextualBeta.
From PTSrk.SelfConsistency Require Import ArithmeticNormalReductionRules ArithmeticSuperdevelopment ArithmeticPositiveActions ArithmeticPositiveSyntax ArithmeticPositiveClosureSyntax ArithmeticRelativeInstanceSyntax ArithmeticFiniteTableInduction ArithmeticFiniteRelationInduction ArithmeticFiniteSetActions ArithmeticFiniteComprehension.
From PTSrk.SelfConsistency Require Import ArithmeticPositiveMonotonicity ArithmeticParallelPassCarrier ArithmeticStandardProgressSetup ArithmeticRelativeModelCarrier ArithmeticSuccessorDeductions ArithmeticDigitSubstitution.
Module ArithmeticSuperdevelopmentPass.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeInstanceSyntax.ArithmeticRelativeInstanceSyntax ArithmeticWorkerBodyParallelProgram.ArithmeticWorkerBodyParallelProgram ArithmeticMembershipInterpretation.ArithmeticMembershipInterpretation.
Local Abbreviation super:=ArithmeticSuperdevelopment.model.
Section Rule.
Variables (G:list formula) (V R m D N e x:term).
Hypotheses (M:derives G (super V R m D)) (H:derives G (Le x V)).
Definition case_for r S h:=branch r G V S h D (Succ V) x (member D x).
Local Ltac begin_rule k:=
 pose proof (push k V G _ M) as MM;unfold raise in MM;rewrite ArithmeticSuperdevelopment.model_rename in MM;
 pose proof (push k V G _ H) as HH;unfold raise in HH;cbn [rename_formula] in HH;
 unfold case_for,branch,raise;rewrite ArithmeticFiniteSetActions.member_rename;
 match goal with |-derives (?F::?K) (member ?Q ?z)=>let E:=fresh "E" in
 pose proof (and_left _ _ _ (here K F)) as E;
 rewrite <-membership_inst;eapply eq_subst;[exact E|];rewrite membership_inst;
 let HB:=fresh "HB" in match type of E with derives _ (Eq ?src ?dest)=>
 assert (HB:derives (F::K) (Le src (up k V))) by (eapply left_equality;[apply symmetry;exact E|apply under;exact HH]) end end.
Local Ltac premise c S h j xs:=
 match goal with |-derives ?K _=>let F:=fresh "prem" in pose proof (recursive_premise K c S h D (Succ V) x j Context xs ltac:(cbn;lia) eq_refl (here _ _)) as F end.
Definition identity:case_for normal_rule N e.
Proof. begin_rule 2;eapply and_right;eapply ArithmeticSuperdevelopment.refl;[relax MM|exact HB]. Defined.
Definition binder (l:bool):case_for (binder_rule (binder_tag l)) R m.
Proof. destruct l;
 [begin_rule 5;premise (binder_rule TLam) R m 0 [Var 0;Var 1;Var 3];premise (binder_rule TLam) R m 1 [Succ (Var 0);Var 2;Var 4];eapply and_right;eapply (ArithmeticSuperdevelopment.binder _ true)
 |begin_rule 5;premise (binder_rule TPi) R m 0 [Var 0;Var 1;Var 3];premise (binder_rule TPi) R m 1 [Succ (Var 0);Var 2;Var 4];eapply and_right;eapply (ArithmeticSuperdevelopment.binder _ false)];first [relax MM|exact prem|exact prem0|exact HB]. Defined.
Definition rigid_case shape:case_for (rigid_rule shape) R m.
Proof. destruct shape.
 - begin_rule 5;premise (rigid_rule SortHead) R m 0 [Var 0;Var 1;rigid SortHead (Var 4) (Var 5)];premise (rigid_rule SortHead) R m 1 [Var 0;Var 2;Var 3];eapply and_right;eapply ArithmeticSuperdevelopment.application;[relax MM|exact prem|exact prem0|exact HB].
 - begin_rule 5;premise (rigid_rule VariableHead) R m 0 [Var 0;Var 1;rigid VariableHead (Var 4) (Var 5)];premise (rigid_rule VariableHead) R m 1 [Var 0;Var 2;Var 3];eapply and_right;eapply ArithmeticSuperdevelopment.application;[relax MM|exact prem|exact prem0|exact HB].
 - begin_rule 6;premise (rigid_rule ProductHead) R m 0 [Var 0;Var 1;rigid ProductHead (Var 4) (Var 5)];premise (rigid_rule ProductHead) R m 1 [Var 0;Var 2;Var 3];eapply and_right;eapply ArithmeticSuperdevelopment.application;[relax MM|exact prem|exact prem0|exact HB].
 - begin_rule 6;premise (rigid_rule ApplicationHead) R m 0 [Var 0;Var 1;rigid ApplicationHead (Var 4) (Var 5)];premise (rigid_rule ApplicationHead) R m 1 [Var 0;Var 2;Var 3];eapply and_right;eapply ArithmeticSuperdevelopment.application;[relax MM|exact prem|exact prem0|exact HB].
Defined.
Definition beta:case_for beta_rule R m.
Proof. begin_rule 7;premise beta_rule R m 0 [Var 0;Var 1;binary TLam (Var 3) (Var 4)];premise beta_rule R m 1 [Var 0;Var 2;Var 5].
 match goal with |-derives ?K _=>pose proof (external_premise K beta_rule R m D (Succ V) x 0 Substitute [Zero;Var 5;Var 4;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as GS end.
 eapply and_right;eapply ArithmeticSuperdevelopment.beta;[relax MM|exact prem|exact prem0|exact GS|exact HB]. Defined.
End Rule.
Definition from_closed G V R m N e D (M:derives G (super V R m D)):derives G (closed (relation V R m N e) D (Succ V)).
Proof.
 pose proof (renaming _ _ S M) as MM;rewrite ArithmeticSuperdevelopment.model_rename in MM.
 apply all_intro,imp_intro,imp_intro,imp_intro.
 match goal with |-derives ?K _=>assert (MV:derives K (super (shift_term V) (shift_term R) (shift_term m) (shift_term D))) by (relax MM);
 assert (HV:derives K (Le (Var 0) (shift_term V))) by (apply reflects;apply under,here) end.
 eapply or_elim;[apply here| |].
 - eapply (run [normal_rule] _ (shift_term V) (shift_term N) (shift_term e) (shift_term D) (Succ (shift_term V)) (Var 0));[split;[eapply identity;[apply under;exact MV|apply under;exact HV]|exact tt]|rewrite program_self;apply here].
 - eapply (run structural _ (shift_term V) (shift_term R) (shift_term m) (shift_term D) (Succ (shift_term V)) (Var 0));[|rewrite program_self;apply here].
   repeat split;first [eapply binder with (l:=false)|eapply binder with (l:=true)|eapply rigid_case|eapply beta|exact tt];first [apply under;exact MV|apply under;exact HV].
Defined.
Theorem from_pass G V W R m S p N e Q D n t u (HV:derives G (Le V W)) (HR:derives G (Le m p)) (HI:derives G (ArithmeticPositiveMonotonicity.included R S m))
 (L:derives G (model V R m N e Q)) (M:derives G (super W S p D)) (F:derives G (pass V Q n t u)):
 derives G (pass W D n t u).
Proof.
 assert (P:derives G (ArithmeticFiniteRelationInduction.preservation (relation V R m N e) (membership D) (Succ V))).
 {eapply ArithmeticParallelPassCarrier.preservation_law;[exact HV|exact HR|exact HI|apply reflexive|apply ArithmeticStandardProgressSetup.included_identity|eapply from_closed;exact M]. }
 pose proof (ArithmeticFiniteRelationInduction.induction G _ (membership D) Q _ (membership_bounded D) L P) as I.
 apply and_intro;[eapply transitive;[eapply and_left;exact F|apply successor_monotone;exact HV]|eapply ArithmeticPositiveMonotonicity.use_included;[exact I|eapply and_left;exact F|eapply and_right;exact F]].
Qed.
Theorem lift G V W R m S p Q D n t u (HV:derives G (Le V W)) (HR:derives G (Le m p)) (HI:derives G (ArithmeticPositiveMonotonicity.included R S m))
 (L:derives G (super V R m Q)) (M:derives G (super W S p D)) (F:derives G (pass V Q n t u)):
 derives G (pass W D n t u).
Proof. apply and_intro;[eapply transitive;[eapply and_left;exact F|apply successor_monotone;exact HV]|].
 eapply ArithmeticPositiveMonotonicity.use_included;[exact (ArithmeticRelativeModelCarrier.included_models G ArithmeticSuperdevelopment.rules V W R m S p Q D HV HR HI L M)|eapply and_left;exact F|eapply and_right;exact F].
Qed.
End ArithmeticSuperdevelopmentPass.
Print Assumptions ArithmeticSuperdevelopmentPass.from_pass.
Print Assumptions ArithmeticSuperdevelopmentPass.lift.
