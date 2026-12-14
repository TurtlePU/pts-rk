(** Open a functional result of the fixed-observer computation. Its actual
    classifier, lifted telescope, lower worker rows, and component grades
    are selected from the preceding substitution and its stored origin. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticDigitSubstitution ArithmeticFusedZeroTypedApplication StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticDomainDeductions ArithmeticOrderDeductions
 ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticBoundedClauseSyntax
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticTypedVariable ArithmeticContextInsertionSyntax ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerBodyParallelResetGrade ArithmeticFusedBinderAssembly ArithmeticFusedReturnedProduct ArithmeticFusedReturnedOrigin ArithmeticFusedObservedReturn ArithmeticFusedFlatOrigin ArithmeticFusedFlatLift
 ArithmeticFusedSpineOrigin ArithmeticFusedSpineContinue ArithmeticFusedSpineReplay ArithmeticFusedSpineExtension ArithmeticFusedSpineImages ArithmeticFusedZeroVisibleBudget ArithmeticSupportedLiftResult ArithmeticPairSquaring.
Module ArithmeticFusedFlatNext.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module Old:=ArithmeticFusedReturnedOrigin.ArithmeticFusedReturnedOrigin.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation tails:=ArithmeticFusedFlatOrigin.tails.
Local Abbreviation accepts:=ArithmeticFusedFlatOrigin.accepts.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation sq:=ArithmeticPairSquaring.square.
Local Abbreviation shifted:=ArithmeticSupportedLiftResult.shifted.
Local Abbreviation room:=ArithmeticFusedSpineReplay.resources.
Local Abbreviation earlier:=ArithmeticFusedSpineReplay.history.
Local Abbreviation shapes:=ArithmeticFusedSpineOrigin.result.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in get T].
Lemma preserved_sub O Q k C n D A t T r X Z B a i b j g:subst_formula g (Old.preserved O Q k C n D A t T r X Z B a i b j)=
 Old.preserved (subst_parameters g O)(subst_parameters g Q)(st g k)(st g C)(st g n)(st g D)(st g A)(st g t)(st g T)(st g r)(st g X)(st g Z)(st g B)(st g a)(st g i)(st g b)(st g j).
Proof. unfold Old.preserved,ArithmeticFusedReturnedProduct.grades,ArithmeticFusedZeroTypedApplication.grade;cbn [subst_formula];rewrite ArithmeticWorkerBodyParallelResetGrade.fields_subst,
 !typing_subst,!ArithmeticCheckerFacts.fact_subst,!ArithmeticTypedVariable.unary_subst,!ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma result_sub O Q k C n D A t T r X Z g:subst_formula g (Old.result O Q k C n D A t T r X Z)=Old.result (subst_parameters g O)(subst_parameters g Q)(st g k)(st g C)(st g n)(st g D)(st g A)(st g t)(st g T)(st g r)(st g X)(st g Z).
Proof. unfold Old.result;rewrite ArithmeticGroundHornSyntax.block_subst,preserved_sub,!up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma located_sub O Q k C n D t T r X Z a b g:subst_formula g (Old.located O Q k C n D t T r X Z a b)=Old.located (subst_parameters g O)(subst_parameters g Q)(st g k)(st g C)(st g n)(st g D)(st g t)(st g T)(st g r)(st g X)(st g Z)(st g a)(st g b).
Proof. unfold Old.located;cbn [subst_formula];rewrite result_sub,ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma origin_sub O Q k C n D t T r X Z g:subst_formula g (Old.origin O Q k C n D t T r X Z)=Old.origin (subst_parameters g O)(subst_parameters g Q)(st g k)(st g C)(st g n)(st g D)(st g t)(st g T)(st g r)(st g X)(st g Z).
Proof. unfold Old.origin;rewrite ArithmeticGroundHornSyntax.block_subst,located_sub,!up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma tails_sub O Q k C n D t T j V a g:subst_formula g (tails O Q k C n D t T j V a)=tails (subst_parameters g O)(subst_parameters g Q)(st g k)(st g C)(st g n)(st g D)(st g t)(st g T)(st g j)(st g V)(st g a).
Proof. unfold tails,BEx;cbn [subst_formula subst_term lift_subst];rewrite ArithmeticContextInsertionSyntax.binary_subst,origin_sub,!ArithmeticDigitSubstitution.lift_shift.
 change (subst_parameters (lift_subst g) (rename_parameters Datatypes.S O)) with (subst_parameters (ArithmeticGroundHornSyntax.lifts 1 g) (up_parameters 1 O)).
 change (subst_parameters (lift_subst g) (rename_parameters Datatypes.S Q)) with (subst_parameters (ArithmeticGroundHornSyntax.lifts 1 g) (up_parameters 1 Q)).
 rewrite !up_parameters_subst;reflexivity. Qed.
Definition use G O Q k C n D t T j x V a b (A:derives G (accepts O Q k C n D t T j x V)) (L:derives G (Eq x (lam a b))):derives G (tails O Q k C n D t T j V a).
Proof.
 pose (z:=fun i=>match i with 0=>b|_=>a end).
 assert (cap:forall i,i<2->derives G (Le (z i) x)).
 { intros [|[|i]] H;try lia. all: eapply right_equality;[apply symmetry;exact L|apply ArithmeticCallBounds.forget_successor;first [apply ArithmeticBinaryConstructors.second_bound|apply ArithmeticBinaryConstructors.first_bound]]. }
 pose proof (ArithmeticUniversalBlocks.assigned 2 G x _ z cap A) as a0;cbn [subst_formula] in a0;
 rewrite tails_sub,ArithmeticContextInsertionSyntax.binary_subst,!parameters_assign,!ArithmeticLocalAssignments.assign_up in a0.
 exact (imp_elim _ _ _ a0 L).
Qed.
Definition lifted O K k C n E t T a b Z:=BEx (sq E) (And (shifted (rename_parameters Datatypes.S K)(shift_term E)(Var 0))
 (shapes (rename_parameters Datatypes.S O)(rename_parameters Datatypes.S K)(shift_term k)(shift_term C)(shift_term n)(shift_term E)(Var 0)(shift_term t)(shift_term T)(shift_term b)(shift_term a)(shift_term Z))).
Definition next O K Q k C n D E t T j a b V:=BEx V (And (Eq (shift_term V)(pi (shift_term a)(Var 0)))
 (And (Old.origin (rename_parameters Datatypes.S O)(rename_parameters Datatypes.S Q)(shift_term k)(shift_term C)(shift_term n)(shift_term D)(shift_term t)(shift_term T)(shift_term j)(shift_term a)(Var 0))
 (lifted (rename_parameters Datatypes.S O)(rename_parameters Datatypes.S K)(shift_term k)(shift_term C)(shift_term n)(shift_term E)(shift_term t)(shift_term T)(shift_term a)(shift_term b)(Var 0)))).
Lemma history_ren O K S z n k C E t T x V g:rename_formula g (earlier O K S z n k C E t T x V)=earlier (rename_parameters g O)(rename_parameters g K)(rename_parameters g S)(rn g z)(rn g n)(rn g k)(rn g C)(rn g E)(rn g t)(rn g T)(rn g x)(rn g V).
Proof. unfold earlier,ArithmeticFusedSpineExtension.state,ArithmeticFusedZeroVisibleBudget.fields;cbn [rename_formula];rewrite typing_rename,ArithmeticHereditaryNormalSyntax.normal_rename,scoped_rename,ArithmeticHereditaryNormalSyntax.environment_rename,ArithmeticFusedSpineImages.images_ren,!replaced_rename;reflexivity. Qed.
Definition rebuilt G O K S z n k C E t T a b Z (R:derives G (room O K S z)) (H:derives G (earlier O K S z n k C E t T (lam a b)(pi a Z))):
 derives G (lifted O K k C n E t T a b Z).
Proof.
 pose proof (push 1 (sq E) G _ R) as pr;unfold raise in pr;rewrite ArithmeticFusedSpineContinue.replay_ren in pr.
 pose proof (push 1 (sq E) G _ H) as ph;unfold raise in ph;rewrite history_ren,!ArithmeticBinaryConstructors.binary_rename in ph.
 unfold lifted;eapply (ArithmeticBoundedBlockMapping.map_block 1 (sq E));[|exact (ArithmeticFusedFlatLift.old _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R H)].
 apply and_intro;[apply here|eapply and_left;eapply (ArithmeticFusedSpineReplay.discover _ (up_parameters 1 O)(up_parameters 1 K)(up_parameters 1 S)(up 1 z)(up 1 n)(up 1 k)(up 1 C)(up 1 E)(Var 0)(up 1 t)(up 1 T)(up 1 a)(up 1 b)(up 1 a)(up 1 Z));[apply under;exact pr|apply under;exact ph|apply here]].
Qed.
Theorem resume G O K S Q z n k C D E t T j x V a b (R:derives G (room O K S z)) (H:derives G (earlier O K S z n k C E t T x V))
 (A:derives G (accepts O Q k C n D t T j x V)) (L:derives G (Eq x (lam a b))):derives G (next O K Q k C n D E t T j a b V).
Proof.
 pose proof (push 1 V G _ R) as pr;unfold raise in pr;rewrite ArithmeticFusedSpineContinue.replay_ren in pr.
 pose proof (push 1 V G _ H) as ph;unfold raise in ph;rewrite history_ren in ph.
 pose proof (push 1 V G _ L) as pl;unfold raise in pl;cbn [rename_formula] in pl;rewrite ArithmeticBinaryConstructors.binary_rename in pl.
 unfold next;eapply (ArithmeticBoundedBlockMapping.map_block 1 V);[|exact (use _ _ _ _ _ _ _ _ _ _ _ _ _ _ A L)].
 match goal with |-derives (?A0::?ctx) _=>pose proof (here ctx A0) as orig;
 pose proof (and_left _ _ _ orig) as eq;pose proof (under _ A0 _ pl) as eqx;pose proof (under _ A0 _ ph) as hist end.
 apply and_intro;[exact eq|apply and_intro;[get orig|]]. eapply (rebuilt _ (up_parameters 1 O)(up_parameters 1 K)(up_parameters 1 S)(up 1 z));[apply under;exact pr|].
 unfold earlier;do 5 (apply and_intro;[get hist|]);apply and_intro;
 [eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ hist))))))]|
 eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ hist))))))]];
 repeat first [split|exact tt|apply eq_reflexivity|assumption].
Qed.
End ArithmeticFusedFlatNext.
Print Assumptions ArithmeticFusedFlatNext.resume.
