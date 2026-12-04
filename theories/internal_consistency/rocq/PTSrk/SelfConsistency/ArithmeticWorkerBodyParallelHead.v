(** Where a raw simultaneous replacement can create a beta head in a normal
    application. The finite auxiliary typing of the source and the actual
    typed environment determine the product degree at that occurrence. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticRelativeArgumentPruning ArithmeticRawReplacementProgram ArithmeticHereditaryInversion
 ArithmeticHereditaryFacts ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypedShiftLambda ArithmeticTypingInversion
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticNormalizedProgram
 ArithmeticNormalizedFacts ArithmeticSharedEnvironmentAgreement ArithmeticRawReplacementFunctionLeaves
 ArithmeticModelCarrier ArithmeticTypedProductGrades ArithmeticTypedRankDescent ArithmeticJointBetaInputs
 ArithmeticWorkerBodyParallelImage ArithmeticRawReplacementCarrier ArithmeticCallBounds ArithmeticTreeDeductions ArithmeticTypedVariable ArithmeticPairDeductions.
Module ArithmeticWorkerBodyParallelHead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.

Definition variable f := BEx f (Eq (shift_term f) (unary TVar (Var 0))).
Lemma variable_rename f g : rename_formula g (variable f)=variable (rename_term g f).
Proof. unfold variable,BEx;cbn [rename_formula rename_term lift_rename];rewrite unary_rename,!rename_shift;reflexivity. Qed.
Definition variable_intro G f a (H:derives G (Eq (unary TVar a) f)) : derives G (variable f).
Proof.
 apply (ex_intro _ _ a);unfold inst;cbn [subst_formula subst_term replace_zero].
 rewrite !instantiate_shift_term,ArithmeticTypedVariable.unary_subst;cbn [subst_term replace_zero].
 apply and_intro;[eapply right_equality;[exact H|apply ArithmeticCallBounds.forget_successor;apply ArithmeticPairDeductions.right_bound]|apply symmetry;exact H].
Defined.
Definition output_plan : ArithmeticRelativeArgumentPruning.plan (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace) 3 TLam (ArithmeticRawReplacementProgram.selected ArithmeticRawReplacementProgram.Replace)
 [ArithmeticRawReplacementProgram.variable_rule; ArithmeticRawReplacementProgram.binder_rule true].
Proof. unfold ArithmeticRawReplacementProgram.selected;ArithmeticHereditaryInversion.build_plan. Defined.
Definition origin G W R d T h n E f Ann b (MR:derives G (ArithmeticRawReplacementProgram.model W R d T h))
 (HF:derives G (ArithmeticRawReplacementProgram.fact T h ArithmeticRawReplacementProgram.Replace [n;E;f;binary TLam Ann b]))
 (NL:derives G (Not (lambda f))) : derives G (variable f).
Proof.
 assert (Cases:derives G (program_at [ArithmeticRawReplacementProgram.variable_rule;ArithmeticRawReplacementProgram.binder_rule true] W R d T h
  (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;f;binary TLam Ann b]))).
 { eapply ArithmeticRelativeArgumentPruning.prune;[apply output_plan|reflexivity|].
   eapply ArithmeticRelativeHornCases.prune;[apply ArithmeticRawReplacementProgram.selection|].
   eapply ArithmeticRelativeHornCases.member_instance;[exact MR|eapply and_left;exact HF|eapply and_right;exact HF]. }
 eapply run;[|exact Cases];split;[|split;[|exact tt]].
 - unfold branch,raise;rewrite variable_rename.
   eapply variable_intro.
   exact (argument _ ArithmeticRawReplacementProgram.variable_rule R d T h (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace)
    [Var 0;Var 1;unary TVar (Var 2);Var 4] [n;E;f;binary TLam Ann b] 2 eq_refl (here _ _)).
 - pose proof (push 7 W G _ NL) as old;unfold raise,Not in old;cbn [rename_formula] in old;rewrite lambda_rename in old.
   unfold branch,raise;apply false_elim;eapply imp_elim;[apply under;exact old|].
   eapply ArithmeticTypedShiftLambda.shape_equal;[|apply ArithmeticTypedEnvironment.lambda_intro].
   exact (argument _ (ArithmeticRawReplacementProgram.binder_rule true) R d T h (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace)
     [Var 0;Var 1;binary TLam (Var 2) (Var 3);binary TLam (Var 4) (Var 5)]
     [n;E;f;binary TLam Ann b] 2 eq_refl (here _ _)).
Defined.

Definition replacement Q T n E f F := ArithmeticRawReplacementProgram.fact T (Succ (worker_bound Q)) ArithmeticRawReplacementProgram.Replace [n;E;f;F].
Definition raw_model Q T := ArithmeticRawReplacementProgram.model (worker_bound Q) (syntax_table Q) (Succ (syntax_bound Q)) T (Succ (worker_bound Q)).
Lemma replacement_rename Q T n E f F g : rename_formula g (replacement Q T n E f F)=
 replacement (rename_parameters g Q) (rename_term g T) (rename_term g n) (rename_term g E) (rename_term g f) (rename_term g F).
Proof. unfold replacement;rewrite ArithmeticRawReplacementProgram.fact_rename;reflexivity. Qed.
Lemma raw_model_rename Q T g : rename_formula g (raw_model Q T)=raw_model (rename_parameters g Q) (rename_term g T).
Proof. unfold raw_model;rewrite ArithmeticRawReplacementProgram.model_rename;reflexivity. Qed.

Definition image P Q r k C n D E A u:=And (entry P Q r k C n D E A u) (ArithmeticHereditaryNormalSyntax.normal Q n u).
Lemma image_rename P Q r k C n D E A u g : rename_formula g (image P Q r k C n D E A u)=
 image (rename_parameters g P) (rename_parameters g Q) (rename_term g r) (rename_term g k) (rename_term g C)
 (rename_term g n) (rename_term g D) (rename_term g E) (rename_term g A) (rename_term g u).
Proof. unfold image;cbn [rename_formula];rewrite entry_rename,ArithmeticHereditaryNormalSyntax.normal_rename;reflexivity. Qed.
Lemma image_subst P Q r k C n D E A u g : subst_formula g (image P Q r k C n D E A u)=
 image (subst_parameters g P) (subst_parameters g Q) (subst_term g r) (subst_term g k) (subst_term g C)
 (subst_term g n) (subst_term g D) (subst_term g E) (subst_term g A) (subst_term g u).
Proof. unfold image;cbn [subst_formula];rewrite entry_subst,ArithmeticHereditaryNormalSyntax.normal_subst;reflexivity. Qed.
Definition image_equal G P Q r k C n D E A u v (H:derives G (Eq u v)) (I:derives G (image P Q r k C n D E A u)):
 derives G (image P Q r k C n D E A v).
Proof.
 pose proof (eq_subst G u v (image (rename_parameters S P) (rename_parameters S Q) (shift_term r) (shift_term k)
 (shift_term C) (shift_term n) (shift_term D) (shift_term E) (shift_term A) (Var 0))) as M.
 unfold inst in M;rewrite !image_subst,!parameters_inst in M;cbn [subst_term replace_zero] in M;
 rewrite !instantiate_shift_term in M;exact (M H I).
Defined.

(** Eliminate a real typed environment entry. Its actual lookup is identical
    in the raw table, so the promise on lambda images applies to this value. *)
Local Definition from_lookup G P Q J T r k C n D E a i A Ann b
 (MP:derives G (conditions P)) (MQ:derives G (conditions Q))
 (MO:derives G (ArithmeticCheckerFacts.model (syntax_bound J) (syntax_table J) (Succ (syntax_bound J)))) (MR:derives G (raw_model J T))
 (HE:derives G (environment P Q r k C n D E))
 (NI:derives G (ArithmeticCheckerFacts.fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i]))
 (IL:derives G (Le (Succ i) k)) (LA:derives G (lookup P C i A))
 (RAW:derives G (replacement J T n E (unary TVar a) (binary TLam Ann b))) :
 derives G (image P Q r k C n D E A (binary TLam Ann b)).
Proof.
 pose proof (renaming _ _ S HE) as he;rewrite environment_rename in he.
 pose proof (renaming _ _ S MQ) as mq;rewrite conditions_rename in mq.
 pose proof (original_model G P MP) as PS.
 pose proof (original_model G Q MQ) as QS.
 pose proof (worker_model G Q MQ) as QW.
 pose proof (renaming _ _ S PS) as ps;rewrite ArithmeticCheckerFacts.model_rename in ps.
 pose proof (renaming _ _ S QS) as qs;rewrite ArithmeticCheckerFacts.model_rename in qs.
 pose proof (renaming _ _ S QW) as qw;rewrite ArithmeticHereditaryFacts.model_rename in qw.
 pose proof (renaming _ _ S MO) as mo;rewrite ArithmeticCheckerFacts.model_rename in mo.
 pose proof (renaming _ _ S MR) as mr;rewrite raw_model_rename in mr.
 pose proof (renaming _ _ S NI) as ni;rewrite ArithmeticCheckerFacts.fact_rename in ni;cbn [map rename_term] in ni.
 pose proof (renaming _ _ S RAW) as raw;rewrite replacement_rename,unary_rename,binary_rename in raw.
 eapply ex_elim;[exact (ArithmeticTypedEnvironment.use G P Q r k C n D E i A HE IL LA)|].
 unfold shift_formula;rewrite image_rename,binary_rename.
 eapply image_equal with (u:=Var 0).
 - eapply ArithmeticWorkerBodyParallelImage.agree;[relax ps|relax qs|relax qw|relax mo|relax mr|relax ni|
   eapply and_left;eapply and_right;apply here|relax raw].
 - apply and_intro;[eapply and_right;eapply and_right;apply here|].
   eapply ArithmeticTypedEnvironment.normal_entry;[relax mq|relax he|eapply and_left;eapply and_right;apply here].
Defined.

Local Definition from_variable G P Q J T r k C n D E a A Ann b
 (MP:derives G (conditions P)) (MQ:derives G (conditions Q))
 (MO:derives G (ArithmeticCheckerFacts.model (syntax_bound J) (syntax_table J) (Succ (syntax_bound J)))) (MR:derives G (raw_model J T))
 (HE:derives G (environment P Q r k C n D E)) (TY:derives G (typing P k C (unary TVar a) A))
 (RAW:derives G (replacement J T n E (unary TVar a) (binary TLam Ann b))) :
 derives G (image P Q r k C n D E A (binary TLam Ann b)).
Proof.
 pose (V:=normal_bound P);pose (R:=syntax_table P);pose (m:=Succ (syntax_bound P));pose (U:=normal_table P).
 pose proof (push 5 V G _ MP) as mp;unfold raise in mp;rewrite conditions_rename in mp.
 pose proof (push 5 V G _ MQ) as mq;unfold raise in mq;rewrite conditions_rename in mq.
 pose proof (push 5 V G _ MO) as mo;unfold raise in mo;rewrite ArithmeticCheckerFacts.model_rename in mo.
 pose proof (push 5 V G _ MR) as mr;unfold raise in mr;rewrite raw_model_rename in mr.
 pose proof (push 5 V G _ HE) as he;unfold raise in he;rewrite environment_rename in he.
 pose proof (push 5 V G _ RAW) as raw;unfold raise in raw;rewrite replacement_rename,unary_rename,binary_rename in raw.
 eapply run;[|exact (ArithmeticTypingInversion.typing_invert G TVar V R m U (Succ V) k C a A (normal_model G P MP) TY)].
 split;[|exact tt];unfold branch,raise;rewrite image_rename,binary_rename.
 match goal with |-derives ?K _ =>
 let rule:=constr:(ArithmeticNormalizedProgram.typing_variable) in
 let slot:=constr:(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) in
 let args:=constr:([Var 0;Var 1;unary TVar (Var 2);Var 4]) in
 let qs:=constr:([k;C;unary TVar a;A]) in
 let call:=constr:(ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing qs) in
 pose proof (argument K rule R m U (Succ V) slot args qs 0 eq_refl (here _ _)) as ek;
 pose proof (argument K rule R m U (Succ V) slot args qs 1 eq_refl (here _ _)) as ec;
 pose proof (argument K rule R m U (Succ V) slot args qs 2 eq_refl (here _ _)) as ea;
 pose proof (argument K rule R m U (Succ V) slot args qs 3 eq_refl (here _ _)) as et;
 pose proof (external_premise K rule R m U (Succ V) call 0 Natural [Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as ni;
 pose proof (external_premise K rule R m U (Succ V) call 1 Lookup [Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as la;
 pose proof (tests K rule R m U (Succ V) call (here _ _)) as il end.
 cbn [nth] in ea;unfold up in ea;rewrite unary_rename in ea.
 eapply (from_lookup _ (up_parameters 5 P) (up_parameters 5 Q) (up_parameters 5 J) (up 5 T));[apply under;exact mp|apply under;exact mq|apply under;exact mo|apply under;exact mr|apply under;exact he| | | |apply under;exact raw].
 - eapply ArithmeticFactTransport.transport;[|exact ni];split;[eapply ArithmeticTreeDeductions.unary_injective;exact ea|split;[apply eq_reflexivity|exact tt]].
 - eapply right_equality;[exact ek|eapply and_left;exact il].
 - eapply ArithmeticFactTransport.transport;[|exact la];split;[exact ec|split;[apply eq_reflexivity|split;[exact et|exact tt]]].
Defined.


Definition typed_head G P Q J T r k C n D E f A Ann b
 (MP:derives G (conditions P)) (MQ:derives G (conditions Q))
 (MO:derives G (ArithmeticCheckerFacts.model (syntax_bound J) (syntax_table J) (Succ (syntax_bound J))))
 (MR:derives G (raw_model J T)) (HE:derives G (environment P Q r k C n D E))
 (TY:derives G (typing P k C f A)) (NL:derives G (Not (lambda f)))
 (RAW:derives G (replacement J T n E f (binary TLam Ann b))) : derives G (image P Q r k C n D E A (binary TLam Ann b)).
Proof.
 pose proof (renaming _ _ S MP) as mp;rewrite conditions_rename in mp.
 pose proof (renaming _ _ S MQ) as mq;rewrite conditions_rename in mq.
 pose proof (renaming _ _ S MO) as mo;rewrite ArithmeticCheckerFacts.model_rename in mo.
 pose proof (renaming _ _ S MR) as mr;rewrite raw_model_rename in mr.
 pose proof (renaming _ _ S HE) as he;rewrite environment_rename in he.
 pose proof (renaming _ _ S TY) as ty;rewrite typing_rename in ty.
 pose proof (renaming _ _ S RAW) as raw;rewrite replacement_rename,binary_rename in raw.
 eapply ex_elim;[exact (origin G _ _ _ _ _ n E f Ann b MR RAW NL)|].
 unfold shift_formula;rewrite image_rename,binary_rename.
 eapply (from_variable _ (rename_parameters S P) (rename_parameters S Q) (rename_parameters S J) (shift_term T));[relax mp|relax mq|relax mo|relax mr|relax he| |].
 - eapply ArithmeticFactTransport.transport;[|relax ty].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[eapply and_right;apply here|split;[apply eq_reflexivity|exact tt]]]].
 - eapply ArithmeticFactTransport.transport;[|relax raw].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[eapply and_right;apply here|split;[apply eq_reflexivity|exact tt]]]].
Defined.

Definition classified_head G P Q J T r k C n D E f A Ann b
 (MP:derives G (conditions P)) (MQ:derives G (conditions Q))
 (MO:derives G (ArithmeticCheckerFacts.model (syntax_bound J) (syntax_table J) (Succ (syntax_bound J))))
 (MR:derives G (raw_model J T)) (HE:derives G (environment P Q r k C n D E))
 (TY:derives G (typing P k C f A)) (NL:derives G (Not (lambda f)))
 (RAW:derives G (replacement J T n E f (binary TLam Ann b))) : derives G (classified P r k C A).
Proof.
 pose proof (typed_head G P Q J T r k C n D E f A Ann b MP MQ MO MR HE TY NL RAW) as I.
 eapply imp_elim;[eapply and_right;eapply and_left;exact I|apply ArithmeticTypedEnvironment.lambda_intro].
Defined.

(** Both bounds are on the source product, at an arbitrary open occurrence. *)
Definition degree G P Q J T r k C n D E f u A B Ann body a av b bv
 (MP:derives G (conditions P)) (MQ:derives G (conditions Q))
 (MO:derives G (ArithmeticCheckerFacts.model (syntax_bound J) (syntax_table J) (Succ (syntax_bound J))))
 (MR:derives G (raw_model J T)) (HE:derives G (environment P Q r k C n D E))
 (TN:derives G (ArithmeticHereditaryNormalSyntax.normal P k (binary TApp f u)))
 (TY:derives G (typing P k C f (binary TPi A B)))
 (HA:derives G (ArithmeticHereditaryNormalSyntax.normal P k A))
 (TA:derives G (typing P k C A (unary TSort a)))
 (TB:derives G (typing P (Succ k) (binary GExtend C A) B (unary TSort b)))
 (NA:derives G (ArithmeticCheckerFacts.fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;av]))
 (NB:derives G (ArithmeticCheckerFacts.fact (syntax_table P) (Succ (syntax_bound P)) Natural [b;bv]))
 (RAW:derives G (replacement J T n E f (binary TLam Ann body))) :
 derives G (ArithmeticTypedProductGrades.bounds av bv r).
Proof.
 eapply ArithmeticTypedRankDescent.classified_bounds;[exact MP|exact HA|exact TA|exact TB|exact NA|exact NB|].
 eapply (classified_head _ P Q J T);[exact MP|exact MQ|exact MO|exact MR|exact HE|exact TY| |exact RAW].
 exact (ArithmeticJointBetaInputs.source_not_lambda G P k f u MP TN).
Defined.
End ArithmeticWorkerBodyParallelHead.
Print Assumptions ArithmeticWorkerBodyParallelHead.origin.
Print Assumptions ArithmeticWorkerBodyParallelHead.typed_head.
Print Assumptions ArithmeticWorkerBodyParallelHead.classified_head.
Print Assumptions ArithmeticWorkerBodyParallelHead.degree.
