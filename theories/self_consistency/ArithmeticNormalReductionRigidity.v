(** Rigidity in EA for the actual finite contextual closure, including
    transitivity, the optional application rule and computed-head beta. *)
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
Module ArithmeticNormalReductionRigidity.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeInstanceSyntax.ArithmeticRelativeInstanceSyntax ArithmeticNormalReductionInvariant.ArithmeticNormalReductionInvariant.
Local Abbreviation pass:=ArithmeticWorkerBodyParallelProgram.pass.
Local Abbreviation nf_model:=ArithmeticNormalizedFacts.model.
Inductive graph:=Single|Contextual.
Definition op g V R m N e:=match g with Single=>ArithmeticSuperdevelopment.relation V R m|Contextual=>ArithmeticContextualBeta.relation V R m N e end.
Definition graph_model g V R m N e Z:=least (op g V R m N e) Z (Succ V).
Lemma op_rename g V R m N e f:rename (lift_rename f) (op g V R m N e)=op g (rename_term f V) (rename_term f R) (rename_term f m) (rename_term f N) (rename_term f e).
Proof. destruct g;[apply ArithmeticSuperdevelopment.relation_rename|apply ArithmeticContextualBeta.relation_rename]. Qed.
Section Closure.
Variables (G:list formula) (V R m U S h T d Q x:term).
Hypotheses (C:derives G (candidate V T d Q)) (M:derives G (nf_model U S h T d)).
Definition single:branches ArithmeticSuperdevelopment.rules G V R m Q (Succ V) x (inst x (property V T d)).
Proof. exact (ArithmeticNormalReductionRules.identity G V Q R m U S h T d x C M, (ArithmeticNormalReductionRules.binder G V Q R m U S h T d x C M false, (ArithmeticNormalReductionRules.binder G V Q R m U S h T d x C M true, (ArithmeticNormalReductionRules.application G V Q R m U S h T d x C M, (ArithmeticNormalReductionRules.beta G V Q R m U S h T d x C M, tt))))). Defined.
Definition extra:branches ArithmeticContextualBeta.extra G V R m Q (Succ V) x (inst x (property V T d)).
Proof. exact (ArithmeticNormalReductionRules.identity G V Q R m U S h T d x C M, (ArithmeticNormalReductionRules.chain G V Q R m U S h T d x C M, (ArithmeticNormalReductionRules.application G V Q R m U S h T d x C M, tt))). Defined.
Definition shortcut:branches [ArithmeticWorkerBodyParallelProgram.normal_rule] G V R m Q (Succ V) x (inst x (property V T d)).
Proof. exact (ArithmeticNormalReductionRules.shortcut G V Q R m U S h T d x C M, tt). Defined.
Definition structural:branches ArithmeticWorkerBodyParallelProgram.structural G V R m Q (Succ V) x (inst x (property V T d)).
Proof. exact (ArithmeticNormalReductionRules.binder G V Q R m U S h T d x C M false, (ArithmeticNormalReductionRules.binder G V Q R m U S h T d x C M true, (ArithmeticNormalReductionRules.rigid_case G V Q R m U S h T d x C M ArithmeticWorkerBodyParallelProgram.SortHead, (ArithmeticNormalReductionRules.rigid_case G V Q R m U S h T d x C M ArithmeticWorkerBodyParallelProgram.VariableHead, (ArithmeticNormalReductionRules.rigid_case G V Q R m U S h T d x C M ArithmeticWorkerBodyParallelProgram.ProductHead, (ArithmeticNormalReductionRules.rigid_case G V Q R m U S h T d x C M ArithmeticWorkerBodyParallelProgram.ApplicationHead, (ArithmeticNormalReductionRules.beta G V Q R m U S h T d x C M, tt))))))). Defined.
End Closure.
Definition closed_candidate G g V R m N e U S h T d Q (C:derives G (candidate V T d Q)) (M:derives G (nf_model U S h T d)):
 derives G (closed (op g V R m N e) Q (Succ V)).
Proof.
 pose proof (renaming _ _ Datatypes.S C) as CC;rewrite candidate_rename in CC.
 pose proof (renaming _ _ Datatypes.S M) as MM;rewrite ArithmeticNormalizedFacts.model_rename in MM.
 apply all_intro,imp_intro,imp_intro,imp_intro.
 eapply backward;[eapply (use_member _ (property (shift_term V) (shift_term T) (shift_term d)) (shift_term Q) (Succ (shift_term V)) (Var 0));[relax CC|apply under,here]|].
 destruct g;[eapply run;[eapply single;[relax CC|relax MM]|rewrite program_self;apply here]|].
 eapply or_elim;[apply here| |];[eapply or_elim;[apply here| |]|].
 - eapply run;[eapply shortcut;first [relax CC|relax MM]|rewrite program_self;apply here].
 - eapply run;[eapply structural;[relax CC|relax MM]|rewrite program_self;apply here].
 - eapply run;[eapply extra;first [relax CC|relax MM]|rewrite program_self;apply here].
Defined.
Definition stable G g V R m N e U S h T d (M:derives G (nf_model U S h T d)):
 derives G (ArithmeticFiniteTableInduction.table_closed (op g V R m N e) (property V T d) (Succ V)).
Proof.
 pose proof (renaming _ _ Datatypes.S M) as MM;rewrite ArithmeticNormalizedFacts.model_rename in MM.
 apply all_intro,imp_intro,imp_intro;unfold ArithmeticPositiveActions.insert;rewrite op_rename.
 eapply closed_candidate;[|relax MM].
 match goal with |-derives (?F::?K) ?Z=>replace F with Z;[apply here|] end.
 unfold candidate,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity.
Defined.
Theorem normal_fixed G g V R m N e U S h T d Z n t u (M:derives G (nf_model U S h T d)) (L:derives G (graph_model g V R m N e Z)) (F:derives G (pass V Z n t u)) (P:derives G (normal T d n t)):derives G (Eq t u).
Proof.
 eapply imp_elim;[eapply result;[eapply ArithmeticFiniteTableInduction.induction;[apply entry_bounded|exact L|eapply stable;exact M]|exact F]|exact P].
Qed.
End ArithmeticNormalReductionRigidity.
Print Assumptions ArithmeticNormalReductionRigidity.normal_fixed.
