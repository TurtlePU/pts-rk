(** EA constructs an actual output observer for rank-zero replacement.
    Only the input typing, term normality, joint environment and its
    well-formed destination survive in the public statement. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticClauseAssignments ArithmeticLocalAssignments
 ArithmeticWitnessAssignments ArithmeticGroundHornSyntax ArithmeticFormulaActions ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedReplacementSyntax ArithmeticTypedEnvironmentSyntax ArithmeticJointEnvironment ArithmeticTypedModelSyntax ArithmeticFusedWorkerRow
 ArithmeticFusedZeroSelection ArithmeticFusedZeroSelectionActions ArithmeticFusedZeroModelChoice ArithmeticFusedZeroObserved.
Module ArithmeticFusedZeroExistence.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Definition result W B k C n D E t A R V J I:=let N:=ArithmeticTypedModelSyntax.instance W R V J I in
 And (ArithmeticTypedModelSyntax.point W R V J I) (ArithmeticTypedReplacementSyntax.result N N B W J Zero k C n D E t A).
Definition package W B k C n D E t A:=exists_block 4 (ArithmeticTypedModelSyntax.storage W)
 (result (up 4 W) (up 4 B) (up 4 k) (up 4 C) (up 4 n) (up 4 D) (up 4 E) (up 4 t) (up 4 A) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma result_ren W B k C n D E t A R V J I f:rename_formula f (result W B k C n D E t A R V J I)=
 result (rename_term f W) (rename_term f B) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E)
 (rename_term f t) (rename_term f A) (rename_term f R) (rename_term f V) (rename_term f J) (rename_term f I).
Proof. unfold result;cbn [rename_formula];rewrite ArithmeticTypedModelSyntax.point_rename,ArithmeticTypedReplacementSyntax.result_rename,ArithmeticTypedModelSyntax.instance_rename;reflexivity. Qed.
Lemma result_sub W B k C n D E t A R V J I f:subst_formula f (result W B k C n D E t A R V J I)=
 result (subst_term f W) (subst_term f B) (subst_term f k) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f E)
 (subst_term f t) (subst_term f A) (subst_term f R) (subst_term f V) (subst_term f J) (subst_term f I).
Proof. unfold result;cbn [subst_formula];rewrite ArithmeticTypedModelSyntax.point_subst,ArithmeticTypedReplacementSyntax.result_subst,ArithmeticTypedModelSyntax.instance_subst;reflexivity. Qed.
Lemma package_ren W B k C n D E t A f:rename_formula f (package W B k C n D E t A)=
 package (rename_term f W) (rename_term f B) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E)
 (rename_term f t) (rename_term f A).
Proof. unfold package;rewrite block_rename,result_ren,ArithmeticTypedModelSyntax.storage_rename,!up_rename;reflexivity. Qed.
Definition pack G W B k C n D E t A R V J I (H:derives G (result W B k C n D E t A R V J I))
 (S:forall x,In x [R;V;J;I]->derives G (Le x (ArithmeticTypedModelSyntax.storage W))):derives G (package W B k C n D E t A).
Proof. unfold package;eapply (ArithmeticWitnessAssignments.witnesses _ 4 _ _ (fun i=>match i with 0=>I|1=>J|2=>V|_=>R end)).
 - intros [|[|[|[|i]]]] B0;try lia;apply S;cbn [In];auto.
 - rewrite result_sub,!assign_up;exact H. Defined.
Definition total G O K k C n D E L t A (MO:derives G (conditions O)) (MK:derives G (conditions K))
 (WF:derives G (ArithmeticFusedWorkerRow.wf K n D)) (TY:derives G (ArithmeticTypedEnvironmentSyntax.typing O k C t A))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.normal O k t)) (EG:derives G (ArithmeticJointEnvironment.environment O K K L Zero k C n D E)):
 derives G (package (ArithmeticFusedZeroObserved.ceiling O K k C n D E L) (ArithmeticFusedZeroSelection.width O k n E) k C n D E t A).
Proof.
 pose (W:=ArithmeticFusedZeroObserved.ceiling O K k C n D E L).
 eapply (ArithmeticFusedZeroModelChoice.typed G W);intros J f mv R V T I Q S.
 rewrite package_ren.
 apply (pack _ _ _ _ _ _ _ _ _ _ R V T I);[apply and_intro;[exact Q|]|intros x H;rewrite <-ArithmeticTypedModelSyntax.storage_rename;exact (S _ H)].
 rewrite ArithmeticFusedZeroSelectionActions.width_ren;fold (ArithmeticFusedZeroObserved.answer (rename_parameters f O)
 (ArithmeticTypedModelSyntax.instance (rename_term f W) R V T I) (rename_term f k) (rename_term f C) (rename_term f n)
 (rename_term f D) (rename_term f E) (rename_term f t) (rename_term f A)).
 eapply (ArithmeticFusedZeroObserved.run _ (rename_parameters f O) (rename_parameters f K)
 (ArithmeticTypedModelSyntax.instance (rename_term f W) R V T I) _ _ _ _ _ (rename_term f L)).
 - rewrite <-conditions_rename;exact (mv _ MO).
 - rewrite <-conditions_rename;exact (mv _ MK).
 - exact (ArithmeticTypedModelSyntax.ready _ _ _ _ _ _ Q).
 - unfold ArithmeticFusedZeroObserved.room;unfold W;rewrite ArithmeticFusedZeroObserved.ceiling_ren.
   apply and_intro;[apply reflexive|apply and_intro;[apply ArithmeticTypedModelSyntax.syntax_cover|apply ArithmeticTypedModelSyntax.normal_cover]].
 - pose proof (mv _ WF) as H;unfold ArithmeticFusedWorkerRow.wf in H;rewrite ArithmeticCheckerFacts.fact_rename in H;exact H.
 - rewrite <-ArithmeticTypedEnvironmentSyntax.typing_rename;exact (mv _ TY).
 - rewrite <-ArithmeticHereditaryNormalSyntax.normal_rename;exact (mv _ NF).
 - pose proof (mv _ EG) as H;rewrite ArithmeticJointEnvironment.environment_rename in H;exact H.
Defined.
End ArithmeticFusedZeroExistence.
Print Assumptions ArithmeticFusedZeroExistence.total.
