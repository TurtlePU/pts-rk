(** A bounded selective memory of actual returned lambda images. Its seven
    fields are ORIGINAL source data and the captured environment; observers
    and clocks stay fixed. Every witness bound follows from the actual return. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticPairDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticBoundedBlockMapping ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters
 ArithmeticFusedZeroSelection ArithmeticFusedCapturedCapsule ArithmeticFusedRetainedClosure ArithmeticFusedClosureEnvironment ArithmeticFusedClosureBudget
 ArithmeticFusedCapturedIndexReturn ArithmeticFusedCapturedNumerics ArithmeticFusedCapturedPrefix ArithmeticFusedFutureFrameEntries ArithmeticWorkerConstructionSetup ArithmeticFusedAtomicAppendBudget ArithmeticFusedZeroSortedResult ArithmeticFusedClosureClassifiers ArithmeticFusedClosureIndex ArithmeticHereditaryNormalSyntax ArithmeticFusedClosureStart ArithmeticFusedClosureCapture ArithmeticFusedCapturedOrigin ArithmeticRetainedSourceClassifier ArithmeticRetainedSourceOrigin ArithmeticTypingOffsetReamount.
Module ArithmeticFusedCapturedMemory.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Definition box O J m:=ArithmeticFusedZeroSelection.sum [m;ArithmeticFusedAtomicAppendBudget.budget m;normal_bound O;normal_bound J].
Lemma box_ren O J m f:rename_term f (box O J m)=box (rename_parameters f O) (rename_parameters f J) (rename_term f m).
Proof. unfold box;cbn [ArithmeticFusedZeroSelection.sum fold_right rename_term];rewrite ArithmeticFusedAtomicAppendBudget.budget_ren;reflexivity. Qed.
Lemma box_sub O J m f:subst_term f (box O J m)=box (subst_parameters f O) (subst_parameters f J) (subst_term f m).
Proof. unfold box;cbn [ArithmeticFusedZeroSelection.sum fold_right subst_term];rewrite ArithmeticFusedAtomicAppendBudget.budget_sub;reflexivity. Qed.
Definition row O K J P Q m tick n D u V r q k C E t B b:=And (Le q m) (And (ArithmeticTypedEnvironmentSyntax.lambda u)
 (ArithmeticFusedCapturedCapsule.point O K J P Q m q tick k C n D E t B b r u V)).
Definition remembers O K J P Q m tick n D u V r:=exists_block 7 (box O J m)
 (row (up_parameters 7 O) (up_parameters 7 K) (up_parameters 7 J)
 (ArithmeticTypingOffsetParameters.up_parameters 7 P) (ArithmeticTypingOffsetParameters.up_parameters 7 Q)
 (up 7 m) (up 7 tick) (up 7 n) (up 7 D) (up 7 u) (up 7 V) (up 7 r)
 (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma row_ren O K J P Q m tick n D u V r q k C E t B b f:rename_formula f (row O K J P Q m tick n D u V r q k C E t B b)=row
 (rename_parameters f O) (rename_parameters f K) (rename_parameters f J) (ArithmeticTypingOffsetParameters.rename_parameters f P) (ArithmeticTypingOffsetParameters.rename_parameters f Q) (rename_term f m) (rename_term f tick) (rename_term f n) (rename_term f D) (rename_term f u) (rename_term f V) (rename_term f r) (rename_term f q) (rename_term f k) (rename_term f C) (rename_term f E) (rename_term f t) (rename_term f B) (rename_term f b).
Proof. unfold row;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename,ArithmeticFusedCapturedCapsule.point_ren;reflexivity. Qed.
Lemma remembers_ren O K J P Q m tick n D u V r f:rename_formula f (remembers O K J P Q m tick n D u V r)=remembers
 (rename_parameters f O) (rename_parameters f K) (rename_parameters f J) (ArithmeticTypingOffsetParameters.rename_parameters f P) (ArithmeticTypingOffsetParameters.rename_parameters f Q) (rename_term f m) (rename_term f tick) (rename_term f n) (rename_term f D) (rename_term f u) (rename_term f V) (rename_term f r).
Proof. unfold remembers;rewrite ArithmeticBoundedClauseSyntax.block_rename,box_ren,row_ren,!up_parameters_rename,!ArithmeticTypingOffsetParameters.up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma row_sub O K J P Q m tick n D u V r q k C E t B b f:subst_formula f (row O K J P Q m tick n D u V r q k C E t B b)=row
 (subst_parameters f O) (subst_parameters f K) (subst_parameters f J) (ArithmeticTypingOffsetParameters.subst_parameters f P) (ArithmeticTypingOffsetParameters.subst_parameters f Q) (subst_term f m) (subst_term f tick) (subst_term f n) (subst_term f D) (subst_term f u) (subst_term f V) (subst_term f r) (subst_term f q) (subst_term f k) (subst_term f C) (subst_term f E) (subst_term f t) (subst_term f B) (subst_term f b).
Proof. unfold row;cbn [subst_formula];rewrite ArithmeticTypedEnvironmentSyntax.lambda_subst,ArithmeticFusedCapturedCapsule.point_sub;reflexivity. Qed.
Lemma remembers_sub O K J P Q m tick n D u V r f:subst_formula f (remembers O K J P Q m tick n D u V r)=remembers
 (subst_parameters f O) (subst_parameters f K) (subst_parameters f J) (ArithmeticTypingOffsetParameters.subst_parameters f P) (ArithmeticTypingOffsetParameters.subst_parameters f Q) (subst_term f m) (subst_term f tick) (subst_term f n) (subst_term f D) (subst_term f u) (subst_term f V) (subst_term f r).
Proof. unfold remembers;rewrite ArithmeticGroundHornSyntax.block_subst,box_sub,row_sub,!up_parameters_subst,!ArithmeticTypingOffsetParameters.up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma row_bounded O K J P Q m tick n D u V r q k C E t B b:bounded (row O K J P Q m tick n D u V r q k C E t B b).
Proof. unfold row;apply bounded_and;[constructor|apply bounded_and;
 [apply ArithmeticTypedEnvironmentSyntax.lambda_bounded|apply ArithmeticFusedCapturedCapsule.point_bounded]]. Qed.
Lemma remembers_bounded O K J P Q m tick n D u V r:bounded (remembers O K J P Q m tick n D u V r).
Proof. apply exists_bounded,row_bounded. Qed.
Definition remember G O K J P Q m q tick k C n D E t B b r u V
 (H:derives G (ArithmeticFusedCapturedCapsule.point O K J P Q m q tick k C n D E t B b r u V))
 (BQ:derives G (Le q m)) (LAM:derives G (ArithmeticTypedEnvironmentSyntax.lambda u)):
 derives G (remembers O K J P Q m tick n D u V r).
Proof.
 pose proof (and_left _ _ _ H) as RET.
 pose proof (imp_elim _ _ _ (and_right _ _ _ (and_right _ _ _ RET)) LAM) as CL.
 pose proof (and_left _ _ _ (and_right _ _ _ CL)) as TY.
 pose proof (ArithmeticFusedCapturedCapsule.environment G O K J P Q m q tick k C n D E t B b r u V H LAM) as HE.
 pose proof (ArithmeticFusedClosureBudget.bound G m q E BQ (and_left _ _ _ (and_left _ _ _ HE))) as BE.
 assert (BF:forall j,derives G (Le (nth j [k;C;t;B] Zero) (box O J m))).
 { intro j;eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ _ [k;C;t;B] j TY)|].
   unfold box;ArithmeticFusedZeroSelection.pick. }
 assert (BB:derives G (Le b (box O J m))).
 { eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|].
   eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ _
   [n;D;V;ArithmeticCheckerProgram.unary TSort b] 3 (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ RET))))|].
   unfold box;ArithmeticFusedZeroSelection.pick. }
 pose (a:=fun j=>match j with 0=>b|1=>B|2=>t|3=>E|4=>C|5=>k|_=>q end).
 unfold remembers;eapply (ArithmeticWitnessAssignments.witnesses G 7 (box O J m) _ a).
 - intros [|[|[|[|[|[|[|j]]]]]]] hj;try lia;unfold a;
   first [exact BB|exact (BF 0)|exact (BF 1)|exact (BF 2)|exact (BF 3)|
   solve [eapply transitive;[exact BE|unfold box;ArithmeticFusedZeroSelection.pick]]|
   solve [eapply transitive;[exact BQ|unfold box;ArithmeticFusedZeroSelection.pick]]].
 - rewrite row_sub,!parameters_assign,!ArithmeticTypingOffsetParameters.parameters_assign,!ArithmeticLocalAssignments.assign_up;cbn [subst_term a].
   apply and_intro;[exact BQ|apply and_intro;assumption].
Defined.
Definition answer_point O K J P Q m q tick k C n D E t B b r u V:=And
 (ArithmeticFusedRetainedClosure.point O K J P Q m q k C n D E t B b r u V)
 (Imp (ArithmeticTypedEnvironmentSyntax.lambda u) (remembers O K J P Q m tick n D u V r)).
Definition answer O K J P Q m q tick L k C n D E t B b r:=exists_block 2 L
 (answer_point (up_parameters 2 O) (up_parameters 2 K) (up_parameters 2 J)
 (ArithmeticTypingOffsetParameters.up_parameters 2 P) (ArithmeticTypingOffsetParameters.up_parameters 2 Q)
 (up 2 m) (up 2 q) (up 2 tick) (up 2 k) (up 2 C) (up 2 n) (up 2 D) (up 2 E) (up 2 t) (up 2 B) (up 2 b) (up 2 r) (Var 1) (Var 0)).
Lemma answer_point_ren O K J P Q m q tick k C n D E t B b r u V f:rename_formula f (answer_point O K J P Q m q tick k C n D E t B b r u V)=answer_point
 (rename_parameters f O) (rename_parameters f K) (rename_parameters f J) (ArithmeticTypingOffsetParameters.rename_parameters f P) (ArithmeticTypingOffsetParameters.rename_parameters f Q) (rename_term f m) (rename_term f q) (rename_term f tick) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f t) (rename_term f B) (rename_term f b) (rename_term f r) (rename_term f u) (rename_term f V).
Proof. unfold answer_point;cbn [rename_formula];rewrite ArithmeticFusedRetainedClosure.point_ren,ArithmeticTypedEnvironmentSyntax.lambda_rename,remembers_ren;reflexivity. Qed.
Lemma answer_ren O K J P Q m q tick L k C n D E t B b r f:rename_formula f (answer O K J P Q m q tick L k C n D E t B b r)=answer
 (rename_parameters f O) (rename_parameters f K) (rename_parameters f J) (ArithmeticTypingOffsetParameters.rename_parameters f P) (ArithmeticTypingOffsetParameters.rename_parameters f Q) (rename_term f m) (rename_term f q) (rename_term f tick) (rename_term f L) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f t) (rename_term f B) (rename_term f b) (rename_term f r).
Proof. unfold answer;rewrite ArithmeticBoundedClauseSyntax.block_rename,answer_point_ren,!up_parameters_rename,!ArithmeticTypingOffsetParameters.up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma answer_point_sub O K J P Q m q tick k C n D E t B b r u V f:subst_formula f (answer_point O K J P Q m q tick k C n D E t B b r u V)=answer_point
 (subst_parameters f O) (subst_parameters f K) (subst_parameters f J) (ArithmeticTypingOffsetParameters.subst_parameters f P) (ArithmeticTypingOffsetParameters.subst_parameters f Q) (subst_term f m) (subst_term f q) (subst_term f tick) (subst_term f k) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f E) (subst_term f t) (subst_term f B) (subst_term f b) (subst_term f r) (subst_term f u) (subst_term f V).
Proof. unfold answer_point;cbn [subst_formula];rewrite ArithmeticFusedRetainedClosure.point_sub,ArithmeticTypedEnvironmentSyntax.lambda_subst,remembers_sub;reflexivity. Qed.
Lemma answer_sub O K J P Q m q tick L k C n D E t B b r f:subst_formula f (answer O K J P Q m q tick L k C n D E t B b r)=answer
 (subst_parameters f O) (subst_parameters f K) (subst_parameters f J) (ArithmeticTypingOffsetParameters.subst_parameters f P) (ArithmeticTypingOffsetParameters.subst_parameters f Q) (subst_term f m) (subst_term f q) (subst_term f tick) (subst_term f L) (subst_term f k) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f E) (subst_term f t) (subst_term f B) (subst_term f b) (subst_term f r).
Proof. unfold answer;rewrite ArithmeticGroundHornSyntax.block_subst,answer_point_sub,!up_parameters_subst,!ArithmeticTypingOffsetParameters.up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma answer_point_bounded O K J P Q m q tick k C n D E t B b r u V:bounded (answer_point O K J P Q m q tick k C n D E t B b r u V).
Proof. unfold answer_point;apply bounded_and;[apply ArithmeticFusedRetainedClosure.point_bounded|apply bounded_imp;
 [apply ArithmeticTypedEnvironmentSyntax.lambda_bounded|apply remembers_bounded]]. Qed.
Lemma answer_bounded O K J P Q m q tick L k C n D E t B b r:bounded (answer O K J P Q m q tick L k C n D E t B b r).
Proof. apply exists_bounded,answer_point_bounded. Qed.
Definition from_capsule G O K J P Q m q tick L k C n D E t B b r
 (H:derives G (ArithmeticFusedCapturedCapsule.result O K J P Q m q tick L k C n D E t B b r))
 (BQ:derives G (Le q m)):derives G (answer O K J P Q m q tick L k C n D E t B b r).
Proof.
 pose proof (push 2 L G _ BQ) as PQ.
 unfold answer;eapply ArithmeticBoundedBlockMapping.map_block;[|exact H].
 apply and_intro;[eapply and_left;apply here|apply imp_intro].
 eapply (remember _ (up_parameters 2 O) (up_parameters 2 K) (up_parameters 2 J)
 (ArithmeticTypingOffsetParameters.up_parameters 2 P) (ArithmeticTypingOffsetParameters.up_parameters 2 Q)
 (up 2 m) (up 2 q) (up 2 tick) (up 2 k) (up 2 C) (up 2 n) (up 2 D) (up 2 E) (up 2 t) (up 2 B) (up 2 b) (up 2 r) (Var 1) (Var 0));
 [apply under,here|do 2 apply under;exact PQ|apply here].
Defined.
Definition total G O P0 s v q k C Env t B b bv r
 (IN:derives G (ArithmeticFusedCapturedIndexReturn.inputs O P0 s v q k C Env t B b bv r))
 (CB:derives G (ArithmeticFusedClosureClassifiers.all O
 (ArithmeticWorkerConstructionSetup.source (ArithmeticFusedFutureFrameEntries.worker s)) (ArithmeticFusedFutureFrameEntries.bound s) q k C
 (ArithmeticFusedFutureFrameEntries.depth v) Env))
 (LIVE:derives G (ArithmeticFusedClosureIndex.live q k (ArithmeticFusedFutureFrameEntries.tick v))):
 derives G (answer O (ArithmeticWorkerConstructionSetup.source (ArithmeticFusedFutureFrameEntries.worker s))
 (ArithmeticFusedFutureFrameEntries.interpretation s) P0 (ArithmeticFusedCapturedPrefix.target s v)
 (ArithmeticFusedFutureFrameEntries.bound s) q (ArithmeticFusedFutureFrameEntries.tick v) (ArithmeticFusedCapturedNumerics.width O s)
 k C (ArithmeticFusedFutureFrameEntries.depth v) (ArithmeticFusedFutureFrameEntries.context v) Env t B b r).
Proof. eapply from_capsule;[exact (ArithmeticFusedCapturedCapsule.total G O P0 s v q k C Env t B b bv r IN CB LIVE)|eapply and_left;eapply and_left;exact IN]. Defined.
(** Original typing and the literal environment suffice for a returned
    function. Recover its grades at use, rather than storing top typehood. *)
Definition origin_box O m:=ArithmeticFusedZeroSelection.sum [m;ArithmeticFusedAtomicAppendBudget.budget m;normal_bound O].
Lemma origin_box_ren O m f:rename_term f (origin_box O m)=origin_box (rename_parameters f O) (rename_term f m).
Proof. unfold origin_box;cbn [ArithmeticFusedZeroSelection.sum fold_right rename_term];rewrite ArithmeticFusedAtomicAppendBudget.budget_ren;reflexivity. Qed.
Lemma origin_box_sub O m f:subst_term f (origin_box O m)=origin_box (subst_parameters f O) (subst_term f m).
Proof. unfold origin_box;cbn [ArithmeticFusedZeroSelection.sum fold_right subst_term];rewrite ArithmeticFusedAtomicAppendBudget.budget_sub;reflexivity. Qed.
Definition origin_point O K P Q m tick n D u V q k C E t B:=And (Le q m)
 (And (ArithmeticFusedClosureIndex.live q k tick)
 (And (ArithmeticFusedClosureEnvironment.enveloped O P Q K m q k C n D E)
 (And (ArithmeticTypedEnvironmentSyntax.typing O k C t B)
 (And (ArithmeticHereditaryNormalSyntax.normal O k t)
 (And (ArithmeticTypedEnvironmentSyntax.lambda t)
 (And (ArithmeticTypedEnvironmentSyntax.replaced K Zero n E t u) (ArithmeticTypedEnvironmentSyntax.replaced K Zero n E B V))))))).
Definition origin O K P Q m tick n D u V:=exists_block 6 (origin_box O m)
 (origin_point (up_parameters 6 O) (up_parameters 6 K)
 (ArithmeticTypingOffsetParameters.up_parameters 6 P) (ArithmeticTypingOffsetParameters.up_parameters 6 Q)
 (up 6 m) (up 6 tick) (up 6 n) (up 6 D) (up 6 u) (up 6 V)
 (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma origin_point_ren O K P Q m tick n D u V q k C E t B f:rename_formula f (origin_point O K P Q m tick n D u V q k C E t B)=origin_point (rename_parameters f O) (rename_parameters f K) (ArithmeticTypingOffsetParameters.rename_parameters f P) (ArithmeticTypingOffsetParameters.rename_parameters f Q) (rename_term f m) (rename_term f tick) (rename_term f n) (rename_term f D) (rename_term f u) (rename_term f V) (rename_term f q) (rename_term f k) (rename_term f C) (rename_term f E) (rename_term f t) (rename_term f B).
Proof. unfold origin_point;cbn [rename_formula];rewrite ArithmeticFusedClosureIndex.live_ren,ArithmeticFusedClosureEnvironment.enveloped_ren,
 ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticHereditaryNormalSyntax.normal_rename,
 ArithmeticTypedEnvironmentSyntax.lambda_rename,!ArithmeticTypedEnvironmentSyntax.replaced_rename;reflexivity. Qed.
Lemma origin_ren O K P Q m tick n D u V f:rename_formula f (origin O K P Q m tick n D u V)=origin (rename_parameters f O) (rename_parameters f K) (ArithmeticTypingOffsetParameters.rename_parameters f P) (ArithmeticTypingOffsetParameters.rename_parameters f Q) (rename_term f m) (rename_term f tick) (rename_term f n) (rename_term f D) (rename_term f u) (rename_term f V).
Proof. unfold origin;rewrite ArithmeticBoundedClauseSyntax.block_rename,origin_box_ren,origin_point_ren,!up_parameters_rename,!ArithmeticTypingOffsetParameters.up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma origin_point_sub O K P Q m tick n D u V q k C E t B f:subst_formula f (origin_point O K P Q m tick n D u V q k C E t B)=origin_point (subst_parameters f O) (subst_parameters f K) (ArithmeticTypingOffsetParameters.subst_parameters f P) (ArithmeticTypingOffsetParameters.subst_parameters f Q) (subst_term f m) (subst_term f tick) (subst_term f n) (subst_term f D) (subst_term f u) (subst_term f V) (subst_term f q) (subst_term f k) (subst_term f C) (subst_term f E) (subst_term f t) (subst_term f B).
Proof. unfold origin_point;cbn [subst_formula];rewrite ArithmeticFusedClosureIndex.live_sub,ArithmeticFusedClosureEnvironment.enveloped_sub,
 ArithmeticTypedEnvironmentSyntax.typing_subst,ArithmeticHereditaryNormalSyntax.normal_subst,
 ArithmeticTypedEnvironmentSyntax.lambda_subst,!ArithmeticTypedEnvironmentSyntax.replaced_subst;reflexivity. Qed.
Lemma origin_sub O K P Q m tick n D u V f:subst_formula f (origin O K P Q m tick n D u V)=origin (subst_parameters f O) (subst_parameters f K) (ArithmeticTypingOffsetParameters.subst_parameters f P) (ArithmeticTypingOffsetParameters.subst_parameters f Q) (subst_term f m) (subst_term f tick) (subst_term f n) (subst_term f D) (subst_term f u) (subst_term f V).
Proof. unfold origin;rewrite ArithmeticGroundHornSyntax.block_subst,origin_box_sub,origin_point_sub,!up_parameters_subst,!ArithmeticTypingOffsetParameters.up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma origin_point_bounded O K P Q m tick n D u V q k C E t B:bounded (origin_point O K P Q m tick n D u V q k C E t B).
Proof. unfold origin_point;repeat first [apply bounded_and|apply ArithmeticFusedClosureIndex.live_bounded|
 apply ArithmeticFusedClosureEnvironment.enveloped_bounded|apply ArithmeticTypedEnvironmentSyntax.typing_bounded|
 apply ArithmeticHereditaryNormalSyntax.normal_bounded|apply ArithmeticTypedEnvironmentSyntax.lambda_bounded|
 apply ArithmeticTypedEnvironmentSyntax.replaced_bounded|constructor]. Qed.
Lemma origin_bounded O K P Q m tick n D u V:bounded (origin O K P Q m tick n D u V).
Proof. apply exists_bounded,origin_point_bounded. Qed.
Definition origin_depth G O K P Q m tick n n' D u V (EQ:derives G (Eq n n'))
 (H:derives G (origin O K P Q m tick n D u V)):
 derives G (origin O K P Q m tick n' D u V).
Proof.
 pose proof (eq_subst G n n' (origin (rename_parameters Datatypes.S O) (rename_parameters Datatypes.S K)
 (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S P) (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S Q)
 (shift_term m) (shift_term tick) (Var 0) (shift_term D) (shift_term u) (shift_term V))) as E.
 unfold inst in E;rewrite !origin_sub,!parameters_inst,!ArithmeticTypingOffsetParameters.parameters_inst,!ArithmeticEquality.instantiate_shift_term in E;
 cbn [subst_term replace_zero] in E;exact (E EQ H).
Defined.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let A:=constr:(and_right _ _ _ H) in field A].
Definition origin_intro G O K P Q m tick n D u V q k C E t B
 (H:derives G (origin_point O K P Q m tick n D u V q k C E t B)):
 derives G (origin O K P Q m tick n D u V).
Proof.
 assert (TY:derives G (ArithmeticTypedEnvironmentSyntax.typing O k C t B)) by (field H).
 assert (HE:derives G (ArithmeticFusedClosureEnvironment.enveloped O P Q K m q k C n D E)) by (field H).
 pose proof (and_left _ _ _ H) as BQ.
 pose proof (ArithmeticFusedClosureBudget.bound G m q E BQ (and_left _ _ _ (and_left _ _ _ HE))) as BE.
 assert (BF:forall j,derives G (Le (nth j [k;C;t;B] Zero) (origin_box O m))).
 { intro j;eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ _ [k;C;t;B] j TY)|].
   unfold origin_box;ArithmeticFusedZeroSelection.pick. }
 pose (a:=fun j=>match j with 0=>B|1=>t|2=>E|3=>C|4=>k|_=>q end).
 unfold origin;eapply (ArithmeticWitnessAssignments.witnesses G 6 (origin_box O m) _ a).
 - intros [|[|[|[|[|[|j]]]]]] hj;try lia;unfold a;
   first [exact (BF 0)|exact (BF 1)|exact (BF 2)|exact (BF 3)|
   solve [eapply transitive;[exact BE|unfold origin_box;ArithmeticFusedZeroSelection.pick]]|
   solve [eapply transitive;[exact BQ|unfold origin_box;ArithmeticFusedZeroSelection.pick]]].
 - rewrite origin_point_sub,!parameters_assign,!ArithmeticTypingOffsetParameters.parameters_assign,!ArithmeticLocalAssignments.assign_up;cbn [subst_term a];exact H.
Defined.
Definition origin_from_start G O S Q W m tick k C t B d D u V E a IT
 (MK:derives G (conditions (ArithmeticWorkerConstructionSetup.source W)))
 (HA:derives G (Le a (ArithmeticTypingOffsetParameters.amount Q))) (BQ:derives G (Le k m))
 (TY:derives G (ArithmeticTypedEnvironmentSyntax.typing O k C t B))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.normal O k t))
 (LAM:derives G (ArithmeticTypedEnvironmentSyntax.lambda t))
 (H:derives G (ArithmeticFusedClosureStart.point O S Q W m k C t B d D u V E)):
 derives G (origin O (ArithmeticWorkerConstructionSetup.source W) S
 (ArithmeticTypingOffsetReamount.at_amount Q a IT) m tick (Add k d) D u V).
Proof.
 eapply (origin_intro G O (ArithmeticWorkerConstructionSetup.source W) S
 (ArithmeticTypingOffsetReamount.at_amount Q a IT) m tick (Add k d) D u V k k C E t B).
 unfold origin_point;apply and_intro;[exact BQ|apply and_intro;[apply ArithmeticFusedClosureIndex.live_initial|]].
 apply and_intro;[exact (ArithmeticFusedClosureEnvironment.enveloped_from_start G O S Q W m k C t B d D u V E a IT MK HA H)|].
 apply and_intro;[exact TY|apply and_intro;[exact NF|apply and_intro;[exact LAM|apply and_intro;field H]]].
Defined.
Definition origin_capture_point G O S Q W m tick k C d D u V a IT t B
 (MK:derives G (conditions (ArithmeticWorkerConstructionSetup.source W)))
 (HA:derives G (Le a (ArithmeticTypingOffsetParameters.amount Q)))
 (NB:derives G (Le (normal_bound O) m))
 (H:derives G (ArithmeticFusedClosureCapture.point O S Q W m k C d D u V t B)):
 derives G (origin O (ArithmeticWorkerConstructionSetup.source W) S
 (ArithmeticTypingOffsetReamount.at_amount Q a IT) m tick (Add k d) D u V).
Proof.
 pose proof (and_left _ _ _ H) as HEAD.
 assert (TY:derives G (ArithmeticTypedEnvironmentSyntax.typing O k C t B)) by (field (and_left _ _ _ HEAD)).
 assert (NF:derives G (ArithmeticHereditaryNormalSyntax.normal O k t)) by (field (and_left _ _ _ HEAD)).
 assert (LA:derives G (ArithmeticTypedEnvironmentSyntax.lambda t)) by (field (and_right _ _ _ HEAD)).
 assert (BQ:derives G (Le k m)) by (eapply transitive;
 [apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ _ [k;C;t;B] 0 TY)|exact NB]).
 pose proof (renaming _ _ Datatypes.S MK) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HA) as PH.
 pose proof (renaming _ _ Datatypes.S BQ) as PB.
 pose proof (renaming _ _ Datatypes.S TY) as PT;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in PT.
 pose proof (renaming _ _ Datatypes.S NF) as PN;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in PN.
 pose proof (renaming _ _ Datatypes.S LA) as PL;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in PL.
 eapply ex_elim;[exact (and_right _ _ _ H)|].
 unfold shift_formula;rewrite origin_ren,ArithmeticTypingOffsetReamount.at_amount_rename.
 eapply (origin_from_start _ (rename_parameters Datatypes.S O) (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S S)
 (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S Q) (ArithmeticWorkerConstructionSetup.rename_parameters Datatypes.S W)
 (shift_term m) (shift_term tick) (shift_term k) (shift_term C) (shift_term t) (shift_term B) (shift_term d)
 (shift_term D) (shift_term u) (shift_term V) (Var 0) (shift_term a) (shift_term IT));
 [apply under;exact PM|apply under;exact PH|apply under;exact PB|apply under;exact PT|apply under;exact PN|apply under;exact PL|
 eapply and_right;apply here].
Defined.
Definition origin_from_capture G O S Q W m tick k C d D u V a IT
 (MK:derives G (conditions (ArithmeticWorkerConstructionSetup.source W)))
 (HA:derives G (Le a (ArithmeticTypingOffsetParameters.amount Q)))
 (NB:derives G (Le (normal_bound O) m))
 (H:derives G (ArithmeticFusedClosureCapture.result O S Q W m k C d D u V)):
 derives G (origin O (ArithmeticWorkerConstructionSetup.source W) S
 (ArithmeticTypingOffsetReamount.at_amount Q a IT) m tick (Add k d) D u V).
Proof.
 pose proof (push 2 (normal_bound O) G _ MK) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 (normal_bound O) G _ HA) as PH.
 pose proof (push 2 (normal_bound O) G _ NB) as PB.
 eapply (eliminate 2 (normal_bound O));[|exact H];unfold raise;rewrite origin_ren,ArithmeticTypingOffsetReamount.at_amount_rename.
 eapply (origin_capture_point _ (up_parameters 2 O) (ArithmeticTypingOffsetParameters.up_parameters 2 S)
 (ArithmeticTypingOffsetParameters.up_parameters 2 Q) (ArithmeticWorkerConstructionSetup.up_parameters 2 W)
 (up 2 m) (up 2 tick) (up 2 k) (up 2 C) (up 2 d) (up 2 D) (up 2 u) (up 2 V) (up 2 a) (up 2 IT) (Var 1) (Var 0));
 [apply under;exact PM|apply under;exact PH|apply under;exact PB|apply here].
Defined.
Local Definition original_head G O k C t B r (H:derives G (ArithmeticFusedCapturedOrigin.proper O k C t B r)):
 derives G (ArithmeticTypedEnvironmentSyntax.lambda t).
Proof. unfold ArithmeticTypedEnvironmentSyntax.lambda;eapply ArithmeticBoundedBlockMapping.map_block;
 [eapply and_left;apply here|exact H]. Defined.
Definition origin_of_capsule G O K J P Q m q tick k C n D E t B b r u V
 (H:derives G (ArithmeticFusedCapturedCapsule.point O K J P Q m q tick k C n D E t B b r u V))
 (BQ:derives G (Le q m)) (LU:derives G (ArithmeticTypedEnvironmentSyntax.lambda u)):
 derives G (origin O K P Q m tick n D u V).
Proof.
 pose proof (and_left _ _ _ H) as RET.
 pose proof (imp_elim _ _ _ (and_right _ _ _ (and_right _ _ _ RET)) LU) as SRC.
 pose proof (ArithmeticFusedCapturedCapsule.environment G O K J P Q m q tick k C n D E t B b r u V H LU) as ENV.
 pose proof (and_left _ _ _ (and_left _ _ _ RET)) as OUT.
 eapply (origin_intro G O K P Q m tick n D u V q k C E t B).
 unfold origin_point;apply and_intro;[exact BQ|apply and_intro;[eapply and_right;eapply and_right;exact H|]].
 apply and_intro;[exact ENV|apply and_intro;[field SRC|apply and_intro;[field SRC|apply and_intro]]].
 - eapply original_head;field SRC.
 - apply and_intro;[eapply and_left;exact OUT|eapply and_left;eapply and_right;exact OUT].
Defined.
Definition origin_of_answer_point G O K J P Q m q tick k C n D E t B b r u V
 (H:derives G (answer_point O K J P Q m q tick k C n D E t B b r u V))
 (LU:derives G (ArithmeticTypedEnvironmentSyntax.lambda u)):
 derives G (origin O K P Q m tick n D u V).
Proof.
 pose proof (imp_elim _ _ _ (and_right _ _ _ H) LU) as R.
 eapply (eliminate 7 (box O J m));[|exact R];unfold raise;rewrite origin_ren.
 eapply (origin_of_capsule _ (up_parameters 7 O) (up_parameters 7 K) (up_parameters 7 J)
 (ArithmeticTypingOffsetParameters.up_parameters 7 P) (ArithmeticTypingOffsetParameters.up_parameters 7 Q)
 (up 7 m) (Var 6) (up 7 tick) (Var 5) (Var 4) (up 7 n) (up 7 D) (Var 3) (Var 2) (Var 1) (Var 0)
 (up 7 r) (up 7 u) (up 7 V));
 [eapply and_right;eapply and_right;apply here|eapply and_left;apply here|eapply and_left;eapply and_right;apply here].
Defined.
(** Mixed provenance belongs to computed nonlambda source heads. A literal
    source lambda needs no captured memory to justify its structural child. *)
Definition selective O K P Q m tick n D t u V:=Imp (Not (ArithmeticTypedEnvironmentSyntax.lambda t))
 (Imp (ArithmeticTypedEnvironmentSyntax.lambda u) (origin O K P Q m tick n D u V)).
Lemma selective_ren O K P Q m tick n D t u V f:rename_formula f (selective O K P Q m tick n D t u V)=selective
 (rename_parameters f O) (rename_parameters f K) (ArithmeticTypingOffsetParameters.rename_parameters f P)
 (ArithmeticTypingOffsetParameters.rename_parameters f Q) (rename_term f m) (rename_term f tick) (rename_term f n)
 (rename_term f D) (rename_term f t) (rename_term f u) (rename_term f V).
Proof. unfold selective,Not;cbn [rename_formula];rewrite !ArithmeticTypedEnvironmentSyntax.lambda_rename,origin_ren;reflexivity. Qed.
Lemma selective_sub O K P Q m tick n D t u V f:subst_formula f (selective O K P Q m tick n D t u V)=selective
 (subst_parameters f O) (subst_parameters f K) (ArithmeticTypingOffsetParameters.subst_parameters f P)
 (ArithmeticTypingOffsetParameters.subst_parameters f Q) (subst_term f m) (subst_term f tick) (subst_term f n)
 (subst_term f D) (subst_term f t) (subst_term f u) (subst_term f V).
Proof. unfold selective,Not;cbn [subst_formula];rewrite !ArithmeticTypedEnvironmentSyntax.lambda_subst,origin_sub;reflexivity. Qed.
Lemma selective_bounded O K P Q m tick n D t u V:bounded (selective O K P Q m tick n D t u V).
Proof. unfold selective,Not;repeat first [apply bounded_imp|apply ArithmeticTypedEnvironmentSyntax.lambda_bounded|apply origin_bounded|constructor]. Qed.
Definition selective_literal G O K P Q m tick n D t u V (LT:derives G (ArithmeticTypedEnvironmentSyntax.lambda t)):
 derives G (selective O K P Q m tick n D t u V).
Proof. apply imp_intro,imp_intro,false_elim;eapply imp_elim;[apply under,here|do 2 apply under;exact LT]. Defined.
Definition selective_rigid G O K P Q m tick n D t u V (NU:derives G (Not (ArithmeticTypedEnvironmentSyntax.lambda u))):
 derives G (selective O K P Q m tick n D t u V).
Proof. apply imp_intro,imp_intro,false_elim;eapply imp_elim;[do 2 apply under;exact NU|apply here]. Defined.
Definition selective_of_answer_point G O K J P Q m q tick k C n D E t B b r u V parent
 (H:derives G (answer_point O K J P Q m q tick k C n D E t B b r u V)):
 derives G (selective O K P Q m tick n D parent u V).
Proof. apply imp_intro,imp_intro;eapply origin_of_answer_point;[do 2 apply under;exact H|apply here]. Defined.
End ArithmeticFusedCapturedMemory.
Print Assumptions ArithmeticFusedCapturedMemory.remember.
Print Assumptions ArithmeticFusedCapturedMemory.total.
Print Assumptions ArithmeticFusedCapturedMemory.origin_intro.
Print Assumptions ArithmeticFusedCapturedMemory.origin_from_start.
Print Assumptions ArithmeticFusedCapturedMemory.origin_from_capture.
Print Assumptions ArithmeticFusedCapturedMemory.origin_of_answer_point.
Print Assumptions ArithmeticFusedCapturedMemory.selective_of_answer_point.
