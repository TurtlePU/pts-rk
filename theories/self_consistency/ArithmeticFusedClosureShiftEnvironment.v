(** Actual target-only shifts preserve captured scope, normality and atomic
    images in the SAME compact worker, using a constructed smaller table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedClosureShiftModels ArithmeticFusedClosureShiftPrice ArithmeticFusedZeroSelection ArithmeticFusedSpineImages
 ArithmeticPolynomialEnvironmentTotality ArithmeticPolynomialEnvironmentBounds ArithmeticPolynomialEnvironmentSyntax
 ArithmeticEnvironmentShiftFunctionality ArithmeticEnvironmentLookupFunctionality ArithmeticEnvironmentLookupTotality ArithmeticEnvironmentLookupTotalSyntax
 ArithmeticEnvironmentLookupReconstruction ArithmeticEnvironmentLookupShiftSyntax ArithmeticEnvironmentLookupShiftConstruction
 ArithmeticTypedShiftLambda ArithmeticFactTransport ArithmeticFusedFutureEnvironmentStep
 ArithmeticFusedRankOneReplaySyntax ArithmeticFusedAtomicAppendBudget.
Module ArithmeticFusedClosureShiftEnvironment.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation D:=ArithmeticFusedClosureShiftPrice.seed.
Local Abbreviation cost:=ArithmeticFusedClosureShiftPrice.cost.
Local Abbreviation shifted K E F:=(ArithmeticHereditaryFacts.fact (worker_table K) (Succ (worker_bound K)) ArithmeticHereditaryProgram.EnvShift [E;F]).
Definition data K b n k E F:=And (Le n b) (And (Le k b) (And (Le E b)
 (And (ArithmeticTypedEnvironmentSyntax.scoped K n k E) (And (shifted K E F)
 (And (ArithmeticHereditaryNormalSyntax.environment K n E) (ArithmeticFusedSpineImages.images K k E)))))).
Definition inputs K b X n k E F:=And (ArithmeticFusedClosureShiftModels.models K b X) (data K b n k E F).
Lemma data_ren K b n k E F f:rename_formula f (data K b n k E F)=data (rename_parameters f K)
 (rename_term f b) (rename_term f n) (rename_term f k) (rename_term f E) (rename_term f F).
Proof. unfold data;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.scoped_rename,ArithmeticHereditaryFacts.fact_rename,
 ArithmeticHereditaryNormalSyntax.environment_rename,ArithmeticFusedSpineImages.images_ren;reflexivity. Qed.
Lemma inputs_ren K b X n k E F f:rename_formula f (inputs K b X n k E F)=inputs (rename_parameters f K)
 (rename_term f b) (rename_term f X) (rename_term f n) (rename_term f k) (rename_term f E) (rename_term f F).
Proof. unfold inputs;cbn [rename_formula];rewrite ArithmeticFusedClosureShiftModels.models_ren,data_ren;reflexivity. Qed.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let A:=constr:(and_right _ _ _ H) in field A].
Local Ltac charge H:=eapply transitive;[|exact H];unfold cost;ArithmeticFusedZeroSelection.pick.
Definition scope_at G K b X n k E F Y (M:derives G (ArithmeticFusedClosureShiftModels.models K b X))
 (SH:derives G (shifted K E F)) (SY:derives G (shifted K E Y))
 (SC:derives G (ArithmeticTypedEnvironmentSyntax.scoped K (Succ n) k Y)):
 derives G (ArithmeticTypedEnvironmentSyntax.scoped K (Succ n) k F).
Proof.
 pose proof (and_left _ _ _ M) as MK.
 pose proof (ArithmeticEnvironmentShiftFunctionality.shift_unique G (syntax_bound K) (worker_bound K)
 (syntax_table K) (worker_table K) E Y F (original_model _ _ MK) (worker_model _ _ MK) SY SH) as EQ.
 eapply ArithmeticFactTransport.transport;[|exact SC];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EQ|exact tt]]].
Defined.
Definition scope G K b X n k E F (IN:derives G (inputs K b X n k E F)):
 derives G (ArithmeticTypedEnvironmentSyntax.scoped K (Succ n) k F).
Proof.
 pose proof (and_left _ _ _ IN) as M;pose proof (and_left _ _ _ M) as MK.
 pose proof (and_left _ _ _ (and_right _ _ _ M)) as MX.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ M))) as CS.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ M))) as CW.
 pose proof (ArithmeticFusedClosureShiftModels.scope G K b X M n k E ltac:(field IN) ltac:(field IN) ltac:(field IN) ltac:(field IN)) as OLD.
 pose proof (ArithmeticPolynomialEnvironmentTotality.shift_total G (syntax_bound K) (D b) (syntax_table K)
 (syntax_bound K) (syntax_table K) X (worker_bound K) (worker_table K) n k E
 (original_model _ _ MK) (original_model _ _ MK) MX (worker_model _ _ MK) ltac:(charge CS) ltac:(charge CW) OLD) as EX.
 pose proof (renaming _ _ Datatypes.S IN) as PI;rewrite inputs_ren in PI.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite ArithmeticTypedEnvironmentSyntax.scoped_rename.
 eapply (scope_at _ (rename_parameters Datatypes.S K) (shift_term b) (shift_term X)
 (shift_term n) (shift_term k) (shift_term E) (shift_term F) (Var 0));
 [apply under;field PI|apply under;field PI|eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here].
Defined.
Definition image_old G K b X n k E F i x z (IN:derives G (inputs K b X n k E F))
 (BI:derives G (Le (Succ i) k)) (OLD:derives G (ArithmeticTypedEnvironmentSyntax.get K E i x))
 (NEW:derives G (ArithmeticTypedEnvironmentSyntax.get K F i z)):
 derives G (Not (ArithmeticTypedEnvironmentSyntax.lambda z)).
Proof.
 pose proof (and_left _ _ _ IN) as M;pose proof (and_left _ _ _ M) as MK.
 assert (BX:derives G (Le x b)).
 { eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact (ArithmeticEnvironmentLookupReconstruction.value_bound G
 (worker_bound K) (syntax_table K) (Succ (syntax_bound K)) (worker_table K) E i x (worker_model _ _ MK) OLD)|field IN]. }
 assert (II:derives G (Le i b)) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact BI|field IN]).
 pose proof (ArithmeticFusedClosureShiftModels.lookup_shift G K b X M E F i x ltac:(field IN) II BX ltac:(field IN) OLD) as EX.
 pose proof (ArithmeticFusedSpineImages.use G K k E i x ltac:(field IN) BI OLD) as NO.
 pose proof (renaming _ _ Datatypes.S MK) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S NEW) as PN;rewrite ArithmeticTypedEnvironmentSyntax.get_rename in PN.
 pose proof (renaming _ _ Datatypes.S NO) as PO;unfold Not in PO;cbn [rename_formula] in PO;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in PO.
 eapply ex_elim;[exact EX|];unfold shift_formula,Not;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename.
 pose (K':=rename_parameters Datatypes.S K).
 eapply (ArithmeticFusedSpineImages.transfer _ (Var 0) (shift_term z)).
 - eapply (ArithmeticEnvironmentLookupFunctionality.lookup_unique _ (worker_bound K') (syntax_table K') (Succ (syntax_bound K'))
   (worker_table K') (shift_term F) (shift_term i));[exact (worker_model _ _ (under _ _ _ PM))|eapply and_left;eapply and_right;apply here|apply under;exact PN].
 - apply imp_intro;eapply imp_elim;[do 2 apply under;exact PO|].
   eapply (ArithmeticTypedShiftLambda.reflect _ (syntax_bound K') (syntax_table K') Zero (shift_term x) (Var 0));
   [exact (original_model _ _ (under _ _ _ (under _ _ _ PM)))|eapply and_right;eapply and_right;apply under,here|apply here].
Defined.
Definition image G K b X n k E F i z (IN:derives G (inputs K b X n k E F))
 (BI:derives G (Le (Succ i) k)) (NEW:derives G (ArithmeticTypedEnvironmentSyntax.get K F i z)):
 derives G (Not (ArithmeticTypedEnvironmentSyntax.lambda z)).
Proof.
 pose proof (and_left _ _ _ IN) as M;pose proof (and_left _ _ _ M) as MK.
 pose proof (and_left _ _ _ (and_right _ _ _ M)) as MX.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ M))) as CW.
 pose proof (ArithmeticFusedClosureShiftModels.scope G K b X M n k E ltac:(field IN) ltac:(field IN) ltac:(field IN) ltac:(field IN)) as SC.
 pose proof (ArithmeticEnvironmentLookupTotality.lookup_total G (D b) (syntax_table K) (Succ (syntax_bound K)) X
 (worker_bound K) (worker_table K) E n k i MX (worker_model _ _ MK) ltac:(charge CW) SC BI) as EX.
 pose proof (renaming _ _ Datatypes.S IN) as PI;rewrite inputs_ren in PI.
 pose proof (renaming _ _ Datatypes.S BI) as PB.
 pose proof (renaming _ _ Datatypes.S NEW) as PN;rewrite ArithmeticTypedEnvironmentSyntax.get_rename in PN.
 eapply ex_elim;[exact EX|];unfold shift_formula,Not;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename.
 exact (image_old _ (rename_parameters Datatypes.S K) (shift_term b) (shift_term X) (shift_term n) (shift_term k)
 (shift_term E) (shift_term F) (shift_term i) (Var 0) (shift_term z)
 (under _ _ _ PI) (under _ _ _ PB) (and_right _ _ _ (here _ _)) (under _ _ _ PN)).
Defined.
Definition images G K b X n k E F (IN:derives G (inputs K b X n k E F)):
 derives G (ArithmeticFusedSpineImages.images K k F).
Proof.
 pose proof (push 2 (worker_bound K) G _ IN) as PI;unfold raise in PI;rewrite inputs_ren in PI.
 apply introduce,imp_intro,imp_intro.
 exact (image _ (up_parameters 2 K) (up 2 b) (up 2 X) (up 2 n) (up 2 k) (up 2 E) (up 2 F) (Var 1) (Var 0)
 (under _ _ _ (under _ _ _ PI)) (under _ _ _ (here _ _)) (here _ _)).
Defined.
Definition result K n k F:=And (ArithmeticTypedEnvironmentSyntax.scoped K (Succ n) k F)
 (And (ArithmeticHereditaryNormalSyntax.environment K (Succ n) F) (ArithmeticFusedSpineImages.images K k F)).
Lemma result_ren K n k F f:rename_formula f (result K n k F)=result (rename_parameters f K)
 (rename_term f n) (rename_term f k) (rename_term f F).
Proof. unfold result;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.scoped_rename,
 ArithmeticHereditaryNormalSyntax.environment_rename,ArithmeticFusedSpineImages.images_ren;reflexivity. Qed.
Definition preserve G K b X n k E F (IN:derives G (inputs K b X n k E F)):
 derives G (result K n k F).
Proof.
 pose proof (scope G K b X n k E F IN) as SC.
 apply and_intro;[exact SC|apply and_intro;[|exact (images G K b X n k E F IN)]].
 eapply ArithmeticFusedFutureEnvironmentStep.new_normal;[field (and_left _ _ _ IN)|exact SC|field IN|field IN].
Defined.
Definition transport G J K m n k E F (ROOM:derives G (ArithmeticFusedRankOneReplaySyntax.room J K m))
 (H:derives G (data K (ArithmeticFusedAtomicAppendBudget.budget m) n k E F)):
 derives G (result K n k F).
Proof.
 apply (ArithmeticFusedClosureShiftModels.allocate G J K m (result K n k F) ROOM).
 intros A f mv X MX;rewrite result_ren.
 pose proof (mv _ H) as HH;rewrite data_ren,ArithmeticFusedAtomicAppendBudget.budget_ren in HH.
 exact (preserve A (rename_parameters f K) (ArithmeticFusedAtomicAppendBudget.budget (rename_term f m)) X
 (rename_term f n) (rename_term f k) (rename_term f E) (rename_term f F) (and_intro _ _ _ MX HH)).
Defined.
End ArithmeticFusedClosureShiftEnvironment.
Print Assumptions ArithmeticFusedClosureShiftEnvironment.scope.
Print Assumptions ArithmeticFusedClosureShiftEnvironment.image_old.
Print Assumptions ArithmeticFusedClosureShiftEnvironment.transport.
