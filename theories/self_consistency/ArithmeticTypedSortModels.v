(** Construct the actual destination models for the sort substitution case.
    The seed includes old models and the three new calls, not an assumed result. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCallSyntax ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDomainDeductions
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticBoundedBlockMapping ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticNormalizedProgram ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup ArithmeticTypedModelSyntax ArithmeticTypedModels ArithmeticTypedLiftModelLimits
 ArithmeticTypedReplacementSyntax ArithmeticTypedSort ArithmeticArgumentPruning.
Module ArithmeticTypedSortModels.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Definition seed P Q r n D E a:=Add (syntax_bound P) (Add (syntax_bound Q) (Add (normal_bound Q)
 (Add (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [r;n;E;unary TSort a;unary TSort a])
 (Add (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [r;n;E;unary TSort (nc 0);unary TSort (nc 0)])
 (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [n;D;unary TSort a;unary TSort (nc 0)]))))).
Lemma seed_rename P Q r n D E a f : rename_term f (seed P Q r n D E a)=
 seed (rename_parameters f P) (rename_parameters f Q) (rename_term f r) (rename_term f n)
 (rename_term f D) (rename_term f E) (rename_term f a).
Proof. unfold seed,ArithmeticHereditaryProgram.query,ArithmeticNormalizedProgram.query;cbn [rename_term];
 rewrite !invoke_rename;cbn [map];rewrite !ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition target P Q r n D E a R N T J:=ArithmeticTypedModelSyntax.instance (seed P Q r n D E a) R N T J.
Lemma target_rename P Q r n D E a R N T J f : rename_parameters f (target P Q r n D E a R N T J)=
 target (rename_parameters f P) (rename_parameters f Q) (rename_term f r) (rename_term f n)
 (rename_term f D) (rename_term f E) (rename_term f a) (rename_term f R) (rename_term f N) (rename_term f T) (rename_term f J).
Proof. unfold target;rewrite ArithmeticTypedModelSyntax.instance_rename,seed_rename;reflexivity. Qed.
Definition point P Q r k C n D E a R N T J:=And
 (ArithmeticTypedModelSyntax.point (seed P Q r n D E a) R N T J)
 (ArithmeticTypedReplacementSyntax.result P (target P Q r n D E a R N T J)
 (seed P Q r n D E a) (seed P Q r n D E a) T r k C n D E (unary TSort a) (unary TSort (nc 0))).
Definition package P Q r k C n D E a:=exists_block 4 (ArithmeticTypedModelSyntax.storage (seed P Q r n D E a))
 (point (up_parameters 4 P) (up_parameters 4 Q) (up 4 r) (up 4 k) (up 4 C) (up 4 n)
 (up 4 D) (up 4 E) (up 4 a) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma point_bounded P Q r k C n D E a R N T J : bounded (point P Q r k C n D E a R N T J).
Proof. apply bounded_and;[apply ArithmeticTypedModelSyntax.point_bounded|apply ArithmeticTypedReplacementSyntax.result_bounded]. Qed.
Lemma package_bounded P Q r k C n D E a : bounded (package P Q r k C n D E a).
Proof. apply exists_bounded,point_bounded. Qed.
Lemma point_rename P Q r k C n D E a R N T J f : rename_formula f (point P Q r k C n D E a R N T J)=
 point (rename_parameters f P) (rename_parameters f Q) (rename_term f r) (rename_term f k) (rename_term f C)
 (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f a)
 (rename_term f R) (rename_term f N) (rename_term f T) (rename_term f J).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticTypedModelSyntax.point_rename,ArithmeticTypedReplacementSyntax.result_rename,
 target_rename,!seed_rename,!ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma package_rename P Q r k C n D E a f : rename_formula f (package P Q r k C n D E a)=
 package (rename_parameters f P) (rename_parameters f Q) (rename_term f r) (rename_term f k) (rename_term f C)
 (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f a).
Proof. unfold package;rewrite block_rename,point_rename,ArithmeticTypedModelSyntax.storage_rename,seed_rename,
 !up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Definition in_models G P Q R N T J r k C n D E a v
 (MP:derives G (conditions P)) (MQ:derives G (conditions Q))
 (MK:derives G (conditions (target P Q r n D E a R N T J)))
 (HD:derives G (fact (normal_table Q) (Succ (normal_bound Q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [n;D]))
 (HN:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;v])) : derives G
 (ArithmeticTypedReplacementSyntax.result P (target P Q r n D E a R N T J)
 (seed P Q r n D E a) (seed P Q r n D E a) T r k C n D E (unary TSort a) (unary TSort (nc 0))).
Proof.
 eapply ArithmeticTypedSort.construct;[exact MK| | | | |].
 - eapply (ArithmeticRelativeModelCarrier.two_model_fact G
    (normal_bound Q) (normal_bound (target P Q r n D E a R N T J))
    (syntax_bound Q) (syntax_bound (target P Q r n D E a R N T J))
    (syntax_table Q) R (normal_table Q) N ArithmeticNormalizedProgram.Wf [n;D]).
   + eapply transitive;[|apply ArithmeticTypedModelSyntax.normal_cover];unfold seed;ArithmeticTypedLiftModelLimits.sum_cover.
   + eapply transitive;[|apply ArithmeticTypedModelSyntax.syntax_cover];unfold seed;ArithmeticTypedLiftModelLimits.sum_cover.
   + exact (original_model G Q MQ).
   + exact (original_model G _ MK).
   + exact (normal_model G Q MQ).
   + exact (normal_model G _ MK).
   + exact HD.
 - eapply (ArithmeticModelCarrier.original_fact G (syntax_bound P)
    (syntax_bound (target P Q r n D E a R N T J)) (syntax_table P) R Natural [a;v]);
   [eapply transitive;[|apply ArithmeticTypedModelSyntax.syntax_cover];unfold seed;ArithmeticTypedLiftModelLimits.sum_cover|
    exact (original_model G P MP)|exact (original_model G _ MK)|exact HN].
 - unfold target,ArithmeticTypedModelSyntax.instance;cbn [worker_bound];unfold seed;ArithmeticTypedLiftModelLimits.sum_cover.
 - unfold target,ArithmeticTypedModelSyntax.instance;cbn [worker_bound];unfold seed;ArithmeticTypedLiftModelLimits.sum_cover.
 - eapply transitive;[|apply ArithmeticTypedModelSyntax.normal_cover];unfold seed;ArithmeticTypedLiftModelLimits.sum_cover.
Defined.
Definition construct G P Q r k C n D E a v
 (MP:derives G (conditions P)) (MQ:derives G (conditions Q))
 (HD:derives G (fact (normal_table Q) (Succ (normal_bound Q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [n;D]))
 (HN:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;v])) :
 derives G (package P Q r k C n D E a).
Proof.
 pose proof (push 4 (ArithmeticTypedModelSyntax.storage (seed P Q r n D E a)) G _ MP) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 4 (ArithmeticTypedModelSyntax.storage (seed P Q r n D E a)) G _ MQ) as PQ;unfold raise in PQ;rewrite conditions_rename in PQ.
 pose proof (push 4 (ArithmeticTypedModelSyntax.storage (seed P Q r n D E a)) G _ HD) as PD;unfold raise in PD;rewrite fact_rename in PD;cbn [map rename_term] in PD.
 pose proof (push 4 (ArithmeticTypedModelSyntax.storage (seed P Q r n D E a)) G _ HN) as PN;unfold raise in PN;rewrite fact_rename in PN;cbn [map rename_term] in PN.
 unfold package;eapply ArithmeticBoundedBlockMapping.map_block;
 [|exact (ArithmeticTypedModels.construct G (seed P Q r n D E a))].
 apply and_intro.
 - apply here.
 - eapply (in_models _ (up_parameters 4 P) (up_parameters 4 Q));
   [apply under;exact PM|apply under;exact PQ| |apply under;exact PD|apply under;exact PN].
   apply ArithmeticTypedModelSyntax.ready;apply here.
Defined.
End ArithmeticTypedSortModels.
Print Assumptions ArithmeticTypedSortModels.construct.

