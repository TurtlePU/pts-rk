(** Every accepted optional superdevelopment of a locally scoped source
   replays to its identical endpoint within one elementary local budget. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticTypedSourceSuperReplayData ArithmeticTypedSourceSuperReplayBeta ArithmeticTypedSourceSuperReplayInvariant ArithmeticParallelPassBounds ArithmeticParallelPassBudget ArithmeticParallelPassData ArithmeticTermTowerBounds.
Module ArithmeticTypedSourceSuperReplay.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeInstanceSyntax.ArithmeticRelativeInstanceSyntax ArithmeticTypedSourceSuperReplayInvariant.ArithmeticTypedSourceSuperReplayInvariant ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticWorkerBodyParallelProgram.ArithmeticWorkerBodyParallelProgram.

Local Abbreviation loc:=ArithmeticTypedSourceSuperReplayData.local.
Local Abbreviation input:=ArithmeticTypedSourceSuperReplayData.input.
Local Abbreviation val:=ArithmeticTypedSourceSuperReplayData.value.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation super:=ArithmeticSuperdevelopment.model.
Local Abbreviation original:=ArithmeticCheckerFacts.model.
Local Abbreviation fs:=(nat->term).
Section Rules.
Variables (G:list formula) (V C R w Z Q x:term) (p:fs).
Hypotheses (I:derives G (candidate V w p Z Q)) (L:derives G (loc w p Z)) (M:derives G (original C R (Succ C))).
Definition rule_entry r:=branch r G V R (Succ C) Q (Succ V) x (inst x (property V w p Z)).
Local Ltac start k:=
 let h:=fresh "ih" in pose proof (push k V G _ I) as h;unfold raise in h;rewrite candidate_rename in h;
 let h:=fresh "loc0" in pose proof (push k V G _ L) as h;unfold raise in h;rewrite ArithmeticTypedSourceSuperReplayData.local_rename in h;
 let h:=fresh "source" in pose proof (push k V G _ M) as h;unfold raise in h;rewrite ArithmeticCheckerFacts.model_rename in h;
 unfold rule_entry,branch,raise;rewrite renamed_instance,property_rename;
 eapply eq_subst;[eapply and_left;apply here|];rewrite property_inst;apply intro_entry.
Local Ltac prem c j xs:=
 match goal with |-derives ?K _=>let H:=fresh "F" in
 pose proof (recursive_premise K c R (Succ C) Q (Succ V) x j Context xs ltac:(cbn;lia) eq_refl (here _ _)) as H end.
Local Ltac use_child H:=
 eapply imp_elim;[eapply child;[match goal with P1:derives _ (candidate _ _ _ _ _) |- _=>relax P1 end|relax H]|].
Local Ltac child_input q dir:=
 eapply dir;eapply (ArithmeticTypedSourceSuperReplayData.node_inputs _ _ _ q);
 [eapply and_left;match goal with P1:derives _ (loc _ _ _) |- _=>relax P1 end|apply here].
Local Ltac finish_node q H J:= apply imp_intro;eapply (ArithmeticTypedSourceSuperReplayData.join _ _ _ _ q);
 [match goal with L1:derives _ (loc _ _ _) |- _=>relax L1 end|apply here|use_child H;child_input q and_left|use_child J;child_input q and_right].
Definition identity:rule_entry ArithmeticContextualBeta.identity.
Proof. start 2;apply imp_intro;eapply ArithmeticTypedSourceSuperReplayData.identity;[relax loc0|apply here]. Defined.
Definition binder (l:bool):rule_entry (binder_rule (binder_tag l)).
Proof. destruct l.
 - start 5;prem (binder_rule TLam) 0 [Var 0;Var 1;Var 3];prem (binder_rule TLam) 1 [Succ (Var 0);Var 2;Var 4];finish_node LamNode F F0.
 - start 5;prem (binder_rule TPi) 0 [Var 0;Var 1;Var 3];prem (binder_rule TPi) 1 [Succ (Var 0);Var 2;Var 4];finish_node PiNode F F0.
Defined.
Definition application:rule_entry ArithmeticContextualBeta.apply_rule.
Proof. start 5;prem ArithmeticContextualBeta.apply_rule 0 [Var 0;Var 1;Var 3];prem ArithmeticContextualBeta.apply_rule 1 [Var 0;Var 2;Var 4];finish_node AppNode F F0. Defined.
Definition beta:rule_entry beta_rule.
Proof. start 7;prem beta_rule 0 [Var 0;Var 1;binary TLam (Var 3) (Var 4)];prem beta_rule 1 [Var 0;Var 2;Var 5].
 match goal with |-derives ?K _=>pose proof (external_premise K beta_rule R (Succ C) Q (Succ V) x 0 Substitute [Zero;Var 5;Var 4;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as SB end.
 apply imp_intro;eapply ArithmeticTypedSourceSuperReplayBeta.beta;[relax loc0|relax source|apply here|use_child F;child_input AppNode and_left|use_child F0;child_input AppNode and_right|relax SB].
Defined.
Definition all_rules:branches ArithmeticSuperdevelopment.rules G V R (Succ C) Q (Succ V) x (inst x (property V w p Z)).
Proof. exact (identity,(binder false,(binder true,(application,(beta,tt))))). Defined.
End Rules.
Definition closed_candidate G V C R w p Z Q (I:derives G (candidate V w p Z Q)) (L:derives G (loc w p Z)) (M:derives G (original C R (Succ C))):
 derives G (closed (ArithmeticSuperdevelopment.relation V R (Succ C)) Q (Succ V)).
Proof.
 pose proof (renaming _ _ Datatypes.S I) as ii;rewrite candidate_rename in ii.
 pose proof (renaming _ _ Datatypes.S L) as ll;rewrite ArithmeticTypedSourceSuperReplayData.local_rename in ll.
 pose proof (renaming _ _ Datatypes.S M) as mm;rewrite ArithmeticCheckerFacts.model_rename in mm.
 apply all_intro,imp_intro,imp_intro,imp_intro.
 eapply backward;[eapply (use_member _ (property (shift_term V) (shift_term w) (act Datatypes.S p) (shift_term Z)) (shift_term Q) (Succ (shift_term V)) (Var 0));[relax ii|apply under,here]|].
 eapply run;[eapply all_rules;[relax ii|relax ll|relax mm]|rewrite program_self;apply here].
Defined.
Definition stable G V C R w p Z (L:derives G (loc w p Z)) (M:derives G (original C R (Succ C))):
 derives G (ArithmeticFiniteTableInduction.table_closed (ArithmeticSuperdevelopment.relation V R (Succ C)) (property V w p Z) (Succ V)).
Proof.
 pose proof (renaming _ _ Datatypes.S L) as ll;rewrite ArithmeticTypedSourceSuperReplayData.local_rename in ll.
 pose proof (renaming _ _ Datatypes.S M) as mm;rewrite ArithmeticCheckerFacts.model_rename in mm.
 apply all_intro,imp_intro,imp_intro;unfold ArithmeticPositiveActions.insert;rewrite ArithmeticSuperdevelopment.relation_rename.
 eapply closed_candidate;[|relax ll|relax mm].
 match goal with |-derives (?F::?K) ?Z=>replace F with Z;[apply here|] end.
 unfold candidate,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity.
Defined.
Theorem replay G V C R Q w p Z n t u (M:derives G (original C R (Succ C))) (E:derives G (super V R (Succ C) Q))
 (L:derives G (loc w p Z)) (X:derives G (input w p n t)) (D:derives G (pass V Q n t u)):
 derives G (val w p Z n t u).
Proof. eapply imp_elim;[eapply result;[eapply ArithmeticFiniteTableInduction.induction;[apply entry_bounded|exact E|eapply stable;[exact L|exact M]]|exact D]|exact X]. Qed.
Theorem price G V C R Q w p Z n t u (M:derives G (original C R (Succ C))) (E:derives G (super V R (Succ C) Q))
 (L:derives G (loc w p Z)) (X:derives G (input w p n t)) (D:derives G (pass V Q n t u)):
 derives G (And (pass (ArithmeticParallelPassBounds.runs w) Z n t u) (Le (Add n u) (ArithmeticTermTowerBounds.iterate 26 w))).
Proof. pose proof (replay G V C R Q w p Z n t u M E L X D) as H;apply and_intro;[eapply and_left;exact H|eapply ArithmeticParallelPassBudget.sweep_price;
 [eapply ArithmeticOrderDeductions.transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply and_left;exact X]|eapply and_left;eapply and_right;exact H]]. Qed.
End ArithmeticTypedSourceSuperReplay.
Print Assumptions ArithmeticTypedSourceSuperReplay.replay.
Print Assumptions ArithmeticTypedSourceSuperReplay.price.
