(** One common allocation for all rows of a comparison.  The extra allowance
    k pays an independently proved substitution bound on the exposed fields. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticEquality ArithmeticDomainSyntax ArithmeticTermTowerBounds ArithmeticParallelPassBounds ArithmeticTypedSourceGreedyReplay ArithmeticTypedSourceSuperReplayHeight ArithmeticTypedSourceLocalTriangleBudget ArithmeticSuperdevelopmentSubstitutionScope ArithmeticCheckerFacts ArithmeticOriginalModelExistence ArithmeticSuperdevelopment ArithmeticFusedZeroFrameWitnesses ArithmeticSuperdevelopmentSubstitutionRules.
Module ArithmeticSuperdevelopmentComparisonTables.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticParallelPassBounds.ArithmeticParallelPassBounds.
Local Abbreviation data:=ArithmeticTypedSourceGreedyReplay.bound.
Local Abbreviation limit:=ArithmeticSuperdevelopmentSubstitutionScope.limit.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation original:=ArithmeticCheckerFacts.model.
Local Abbreviation super:=ArithmeticSuperdevelopment.model.
Definition seed x:=Add (Succ (data x)) (data x).
Definition main k x:=iterate (k+383) x.
Definition scope k x:=iterate 112 (main k x).
Local Opaque iterate.
Theorem seed_price G x:derives G (Le (seed x) (iterate 306 x)).
Proof.
 rewrite (iterate_add 3 303);eapply transitive;[|apply monotone,ArithmeticTypedSourceGreedyReplay.data_price].
 pose proof (expression_bound (Add (Succ (Var 0)) (Var 0)) G (fun _=>data x) (data x) (fun _=>reflexive _ _)) as H;exact H.
Qed.
Theorem guards k G x:derives G (And (Le (iterate k (seed x)) (main k x))
 (And (Le (raw x) (main k x)) (And (Le (iterate 383 x) (main k x)) (Le (limit (runs x) (main k x)) (scope k x))))).
Proof.
 apply and_intro;[unfold main;rewrite iterate_add;apply monotone;eapply transitive;[apply seed_price|apply height_monotone;lia]|].
 apply and_intro;[eapply transitive;[apply ArithmeticTypedSourceSuperReplayHeight.syntax|unfold main;apply height_monotone;lia]|].
 apply and_intro;[unfold main;apply height_monotone;lia|].
 apply ArithmeticTypedSourceLocalTriangleBudget.scope;[eapply transitive;[apply ArithmeticTypedSourceSuperReplayHeight.graph|unfold main;apply height_monotone;lia]|apply reflexive].
Qed.
Definition original_table G v X (go:forall I f R,move G I f->derives I (original (rename_term f v) R (Succ (rename_term f v)))->derives I (rename_formula f X)):derives G X.
Proof.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G v (Succ v))|].
 eapply (go _ Datatypes.S (Var 0));[intros F H;apply under,renaming;exact H|eapply and_right;apply here].
Defined.
Definition super_table G v R m X (go:forall I f Z,move G I f->derives I (super (rename_term f v) (rename_term f R) (rename_term f m) Z)->derives I (rename_formula f X)):derives G X.
Proof.
 eapply ex_elim;[exact (ArithmeticSuperdevelopment.exists_model G v R m)|].
 eapply (go _ Datatypes.S (Var 0));[intros F H;apply under,renaming;exact H|eapply and_right;apply here].
Defined.
Theorem tables G v b X (go:forall I f R H F,move G I f->derives I (original (rename_term f v) R (Succ (rename_term f v)))->
 derives I (super (rename_term f v) R (Succ (rename_term f v)) H)->derives I (original (rename_term f b) F (Succ (rename_term f b)))->derives I (rename_formula f X)):derives G X.
Proof.
 apply (original_table G v X);intros J f R mf MR.
 apply (super_table J (rename_term f v) R (Succ (rename_term f v)) (rename_formula f X));intros K g H mg MH.
 apply (original_table K (rename_term g (rename_term f b)) (rename_formula g (rename_formula f X)));intros I h F mh MB.
 pose proof (mh _ (mg _ MR)) as mr;rewrite !ArithmeticCheckerFacts.model_rename in mr.
 pose proof (mh _ MH) as mm;rewrite ArithmeticSuperdevelopment.model_rename in mm.
 pose proof (ArithmeticSuperdevelopmentSubstitutionRules.compose _ _ _ _ _ mf mg) as m0.
 pose proof (ArithmeticSuperdevelopmentSubstitutionRules.compose _ _ _ _ _ m0 mh) as m.
 rewrite !ArithmeticDomainSyntax.rename_formula_comp.
 cbn [rename_term] in mr,mm,MB.
 rewrite !ArithmeticEquality.rename_term_comp in mr,mm,MB.
 try rewrite (ArithmeticEquality.rename_term_comp R h g) in mr.
 try rewrite (ArithmeticEquality.rename_term_comp R h g) in mm.
 eapply (go I _ (rename_term (fun i=>h (g i)) R) (rename_term h H) F m);[exact mr|exact mm|exact MB].
Qed.
End ArithmeticSuperdevelopmentComparisonTables.
Print Assumptions ArithmeticSuperdevelopmentComparisonTables.guards.
Print Assumptions ArithmeticSuperdevelopmentComparisonTables.tables.
