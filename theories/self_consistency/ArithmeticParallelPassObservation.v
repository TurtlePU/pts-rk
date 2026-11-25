(** Inversion of a pass from any finite tables, with virtual identity
    observations on normal or atomic-normal children of the shortcut. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticDomainDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticFiniteRelationConsequences ArithmeticPositiveSyntax
 ArithmeticPositiveClosureSyntax ArithmeticHornClosureLaws ArithmeticHornProofs ArithmeticNormalizedFacts ArithmeticNormalizedProgram
 ArithmeticBinaryConstructors ArithmeticNormalAtomicView ArithmeticNormalViews ArithmeticNormalInversion ArithmeticTypedEnvironmentSyntax
 ArithmeticArgumentPruning ArithmeticReadbackNodeCases ArithmeticWorkerBodyParallelProgram.
Module ArithmeticParallelPassObservation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticWorkerBodyParallelProgram.ArithmeticWorkerBodyParallelProgram.
Definition ren f (p:nat->term):=fun i=>rename_term f (p i).
Definition sub f (p:nat->term):=fun i=>subst_term f (p i).
Definition frame (p:nat->term):=And (ArithmeticCheckerFacts.model (p 2) (p 1) (Succ (p 2)))
 (And (ArithmeticNormalizedFacts.model (p 4) (p 6) (p 7) (p 3) (Succ (p 4)))
 (model (p 0) (p 1) (Succ (p 2)) (p 3) (Succ (p 4)) (p 5))).
Definition plain (p:nat->term) (atomic:bool) n t:=ArithmeticNormalizedFacts.fact (p 3) (Succ (p 4))
 (if atomic then ArithmeticNormalizedProgram.AtomicNormal else ArithmeticNormalizedProgram.Normal) [n;t].
Definition fixed (p:nat->term) n t:=Or (plain p false n t) (plain p true n t).
Definition actual (p:nat->term) n t u:=pass (p 0) (p 5) n t u.
Definition same p n t u:=And (fixed p n t) (Eq t u).
Definition obs p n t u:=Or (same p n t u) (actual p n t u).
Lemma frame_rename p f:rename_formula f (frame p)=frame (ren f p).
Proof. unfold frame;cbn [rename_formula];rewrite ArithmeticCheckerFacts.model_rename,ArithmeticNormalizedFacts.model_rename,model_rename;reflexivity. Qed.
Lemma plain_rename p a n t f:rename_formula f (plain p a n t)=plain (ren f p) a (rename_term f n) (rename_term f t).
Proof. unfold plain;rewrite ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Lemma fixed_rename p n t f:rename_formula f (fixed p n t)=fixed (ren f p) (rename_term f n) (rename_term f t).
Proof. unfold fixed;cbn [rename_formula];rewrite !plain_rename;reflexivity. Qed.
Lemma same_rename p n t u f:rename_formula f (same p n t u)=same (ren f p) (rename_term f n) (rename_term f t) (rename_term f u).
Proof. unfold same;cbn [rename_formula];rewrite fixed_rename;reflexivity. Qed.
Lemma actual_rename p n t u f:rename_formula f (actual p n t u)=actual (ren f p) (rename_term f n) (rename_term f t) (rename_term f u).
Proof. unfold actual;rewrite pass_rename;reflexivity. Qed.
Lemma obs_rename p n t u f:rename_formula f (obs p n t u)=obs (ren f p) (rename_term f n) (rename_term f t) (rename_term f u).
Proof. unfold obs;cbn [rename_formula];rewrite same_rename,actual_rename;reflexivity. Qed.
Lemma obs_subst p n t u f:subst_formula f (obs p n t u)=obs (sub f p) (subst_term f n) (subst_term f t) (subst_term f u).
Proof. unfold obs,same,fixed,plain,actual;unfold ArithmeticNormalizedFacts.fact;cbn [subst_formula];rewrite !ArithmeticCheckerFacts.fact_subst,pass_subst;reflexivity. Qed.
Lemma obs_bounded p n t u:bounded (obs p n t u).
Proof. unfold obs,same,fixed,plain,actual,pass;apply bounded_or;[apply bounded_and;[apply bounded_or;apply fact_bounded|constructor]|apply fact_bounded]. Qed.

Definition normal_case G p n t v:branch normal_rule G (p 0) (p 3) (Succ (p 4)) (p 5) (Succ (p 0))
 (query n t v) (same p n t v).
Proof.
 unfold branch,raise;rewrite same_rename.
 match goal with |-derives ?K _=>
 let args:=constr:(argument K normal_rule (p 3) (Succ (p 4)) (p 5) (Succ (p 0)) Context
 [Var 0;Var 1;Var 1] [n;t;v]) in
 pose proof (args 0 eq_refl (here _ _)) as en;pose proof (args 1 eq_refl (here _ _)) as et;pose proof (args 2 eq_refl (here _ _)) as ev;
 pose proof (external_premise K normal_rule (p 3) (Succ (p 4)) (p 5) (Succ (p 0)) (query n t v) 0
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [Var 0;Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as norm end.
 apply and_intro;[apply or_left; eapply ArithmeticFactTransport.transport;[|exact norm];
 split;[exact en|split;[exact et|exact tt]]|eapply transitivity;[apply symmetry;exact et|exact ev]].
Defined.
Definition structural_at (p:nat->term) n t v:=program_at structural (p 0) (p 1) (Succ (p 2)) (p 5) (Succ (p 0)) (query n t v).
Definition unfold_obs G p n t v (M:derives G (frame p)) (H:derives G (obs p n t v)):
 derives G (Or (same p n t v) (structural_at p n t v)).
Proof.
 eapply or_elim;[exact H|apply or_left,here|].
 match goal with |-derives ?K _=>
 pose proof (ArithmeticFiniteRelationConsequences.invert K (relation (p 0) (p 1) (Succ (p 2)) (p 3) (Succ (p 4)))
 (p 5) (Succ (p 0)) (query n t v) ltac:(unfold relation;constructor;apply operator_bounded)
 (under _ _ _ (and_right _ _ _ (and_right _ _ _ M))) (and_left _ _ _ (here _ _)) (and_right _ _ _ (here _ _))) as E end.
 match goal with |-derives ?K _=>assert (F:derives K (Or (program_at [normal_rule] (p 0) (p 3) (Succ (p 4)) (p 5) (Succ (p 0)) (query n t v)) (structural_at p n t v))) end.
 { unfold structural_at,program_at;rewrite !ArithmeticHornClosureLaws.instance_formula;exact E. }
 eapply or_elim;[exact F|apply or_left|apply or_right,here].
 eapply (run [normal_rule] _ (p 0) (p 3) (Succ (p 4)) (p 5) (Succ (p 0)) (query n t v));[split;[apply normal_case|exact tt]|apply here].
Defined.
End ArithmeticParallelPassObservation.
Print Assumptions ArithmeticParallelPassObservation.unfold_obs.
