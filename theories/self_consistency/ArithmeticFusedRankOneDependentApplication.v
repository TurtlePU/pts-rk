(** Finish the actual dependent contraction in a positive structural row.
    The generated body's rank-zero replacement supplies both the subject and
    its substituted classifier. The original classifier image is a separate
    structural child and is identified by proved normal-type naturality. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticClauseAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryProgram
 ArithmeticHereditaryFacts ArithmeticHereditaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedEnvironment ArithmeticTypedReplacementSyntax ArithmeticTypedSingleSetup ArithmeticElementaryNormalTypeNaturality ArithmeticJointApplicationBounds
 ArithmeticJointApplicationAssembly ArithmeticFusedZeroSelection ArithmeticFusedWorkerStep ArithmeticFusedBetaReset ArithmeticFusedRankOneBeta
 ArithmeticFusedRankOneClassifierAlignment ArithmeticFactTransport ArithmeticBinaryConstructors.
Module ArithmeticFusedRankOneDependentApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition budget (f:nat->term) t body:=ArithmeticFusedZeroSelection.sum
 [Succ Zero;f 0;f 2;t;f 5;f 8;f 9;f 10;ArithmeticFusedRankOneBeta.output (f 0) body (f 8) (f 9)].
Definition room N Q f t body:=let B:=budget f t body in And (ArithmeticFusedRankOneClassifierAlignment.limits N Q B)
 (Le (ArithmeticJointApplicationBounds.limit B) (worker_bound N)).
Definition data P N Q k C t ann body b (f:nat->term) bv:=And (conditions Q)
 (And (ArithmeticFusedRankOneClassifierAlignment.natural N Q f) (And (Le (syntax_bound N) (syntax_bound Q))
 (And (Le (normal_bound N) (normal_bound Q)) (And (room N Q f t body)
 (And (replaced N (Succ Zero) (f 0) (f 2) t (binary TLam ann body))
 (And (ArithmeticCheckerFacts.fact (syntax_table P) (Succ (syntax_bound P)) Natural [b;bv])
 (typing P k C (f 7) (unary TSort b)))))))).
Definition result P N Q k C t body (f:nat->term):=ArithmeticTypedReplacementSyntax.result P Q (budget f t body) (worker_bound N) (worker_table N)
 (Succ Zero) k C (f 0) (f 19) (f 2) (binary TApp t (f 5)) (f 7).
Definition acted g (f:nat->term) i:=rename_term g (f i).
Lemma budget_ren f t body g:rename_term g (budget f t body)=budget (acted g f) (rename_term g t) (rename_term g body).
Proof. unfold budget;cbn [ArithmeticFusedZeroSelection.sum fold_right rename_term];rewrite ArithmeticFusedRankOneBeta.output_ren;reflexivity. Qed.
Lemma room_ren N Q f t body g:rename_formula g (room N Q f t body)=room (rename_parameters g N) (rename_parameters g Q) (acted g f) (rename_term g t) (rename_term g body).
Proof. unfold room;cbn [rename_formula];rewrite ArithmeticFusedRankOneClassifierAlignment.limits_ren,ArithmeticJointApplicationBounds.limit_rename,budget_ren;reflexivity. Qed.
Lemma data_ren P N Q k C t ann body b f bv g:rename_formula g (data P N Q k C t ann body b f bv)=data (rename_parameters g P) (rename_parameters g N)
 (rename_parameters g Q) (rename_term g k) (rename_term g C) (rename_term g t) (rename_term g ann) (rename_term g body) (rename_term g b) (acted g f) (rename_term g bv).
Proof. unfold data;cbn [rename_formula];rewrite conditions_rename,ArithmeticFusedRankOneClassifierAlignment.natural_ren,room_ren,replaced_rename,
 ArithmeticCheckerFacts.fact_rename,typing_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma result_ren P N Q k C t body f g:rename_formula g (result P N Q k C t body f)=result (rename_parameters g P) (rename_parameters g N) (rename_parameters g Q)
 (rename_term g k) (rename_term g C) (rename_term g t) (rename_term g body) (acted g f).
Proof. unfold result;rewrite ArithmeticTypedReplacementSyntax.result_rename,budget_ren,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Local Ltac visible:=unfold budget;ArithmeticFusedZeroSelection.pick.
Definition from_value G P N Q k C t ann body b f bv x V (H:derives G (data P N Q k C t ann body b f bv))
 (BR:derives G (Le bv (Succ Zero))) (BX:derives G (Le x (budget f t body))) (BV:derives G (Le V (budget f t body)))
 (A:derives G (ArithmeticFusedWorkerStep.value N Zero (f 0) (f 19) ann body (f 8) (f 9) x V)):derives G (result P N Q k C t body f).
Proof.
 assert (MQ:derives G (conditions Q)) by (get H).
 assert (HI:derives G (ArithmeticFusedRankOneClassifierAlignment.natural N Q f)) by (get H).
 assert (R:derives G (room N Q f t body)) by (get H).
 pose (p:=ArithmeticFusedRankOneClassifierAlignment.fields Q f).
 pose proof (ArithmeticElementaryNormalTypeNaturality.ready _ _ p HI) as MN.
 pose proof (ArithmeticElementaryNormalTypeNaturality.replace_argument _ _ p HI) as RU.
 pose proof (ArithmeticElementaryNormalTypeNaturality.replace_type _ _ p HI) as RC.
 pose proof (ArithmeticFusedRankOneClassifierAlignment.align G N Q f (budget f t body) V MQ HI (and_left _ _ _ R)
 ltac:(get H) ltac:(get H) ltac:(visible) ltac:(visible) ltac:(visible) BV ltac:(get A)) as EQ.
 assert (RW:derives G (replaced N (Succ Zero) (f 0) (f 2) (binary TApp t (f 5)) x)).
 { eapply (ArithmeticHereditaryConstructors.replace_application _ _ _ _ _ _ _ _ t (f 5) (binary TLam ann body) (f 9) x);
   [exact (worker_model _ _ MN)|get H|exact RU|get A|].
   eapply transitive;[eapply (ArithmeticJointApplicationBounds.replace_bound _ (budget f t body));[visible|visible|visible|visible|visible|
   eapply transitive;[exact BX|apply ArithmeticJointApplicationBounds.node_cover]]|eapply and_right;exact R]. }
 pose proof (ArithmeticJointApplicationAssembly.normal_fact _ N Q ArithmeticNormalizedProgram.Typing [f 0;f 19;x;V] MN MQ ltac:(get H) ltac:(get H) ltac:(get A)) as TT.
 pose proof (ArithmeticJointApplicationAssembly.normal_fact _ N Q ArithmeticNormalizedProgram.Normal [f 0;x] MN MQ ltac:(get H) ltac:(get H) ltac:(get A)) as NF.
 pose proof (ArithmeticTypedEnvironment.class_intro G P (Succ Zero) k C (f 7) b bv ltac:(get H) BR ltac:(get H)) as CL.
 eapply (ArithmeticJointApplicationAssembly.result_of_point _ _ _ _ _ _ _ _ _ _ _ _ _ _ x (f 10));[exact BX|visible|].
 apply and_intro;[exact RW|apply and_intro;[exact RC|apply and_intro]].
 - eapply ArithmeticFactTransport.transport;[|exact TT];do 3 (split;[apply eq_reflexivity|]);split;[exact EQ|exact tt].
 - apply and_intro;[exact NF|apply imp_intro,imp_intro,under,under;exact CL].
Defined.
Definition complete G P N Q k C t ann body b f bv (H:derives G (data P N Q k C t ann body b f bv)) (BR:derives G (Le bv (Succ Zero)))
 (A:derives G (ArithmeticFusedWorkerStep.completed N (ArithmeticFusedRankOneBeta.output (f 0) body (f 8) (f 9)) Zero (f 0) (f 19) ann body (f 8) (f 9))):
 derives G (result P N Q k C t body f).
Proof. pose (B:=ArithmeticFusedRankOneBeta.output (f 0) body (f 8) (f 9)).
 pose proof (push 2 B G _ H) as PH;unfold raise in PH;rewrite data_ren in PH.
 pose proof (push 2 B G _ BR) as PR;unfold raise in PR;cbn [rename_formula] in PR.
 assert (BW:derives G (Le B (budget f t body))) by (unfold B;visible).
 pose proof (push 2 B G _ BW) as PW;unfold raise in PW;cbn [rename_formula] in PW;rewrite budget_ren in PW.
 eapply (eliminate 2 B);[|exact A];unfold raise;rewrite result_ren.
 eapply (from_value _ (up_parameters 2 P) (up_parameters 2 N) (up_parameters 2 Q) (up 2 k) (up 2 C) (up 2 t) (up 2 ann) (up 2 body) (up 2 b) _ (up 2 bv) (Var 1) (Var 0));
 [apply under;exact PH|apply under;exact PR|apply under;eapply transitive;[exact (ArithmeticClauseAssignments.variable_bound 2 B G 1 ltac:(lia))|exact PW]|
 apply under;eapply transitive;[exact (ArithmeticClauseAssignments.variable_bound 2 B G 0 ltac:(lia))|exact PW]|apply here].
Defined.
Definition contract G P S N Q k C t ann body A b f av bv
 (M:derives G (ArithmeticTypedSingleSetup.conditions S)) (H:derives G (data P N Q k C t ann body b f bv))
 (RM:derives G (ArithmeticFusedRankOneBeta.room (ArithmeticTypedSingleSetup.new_source S) (ArithmeticTypedSingleSetup.target S) N (f 0) (f 19) ann body A (f 8) (f 9)))
 (TU:derives G (typing (ArithmeticTypedSingleSetup.source S) (f 0) (f 19) (f 9) A))
 (HL:derives G (ArithmeticFusedBetaReset.lower S Zero (f 0) (f 19) ann body A (f 8) (f 9) av bv)):derives G (result P N Q k C t body f).
Proof. assert (HI:derives G (ArithmeticFusedRankOneClassifierAlignment.natural N Q f)) by (get H).
 apply (complete _ _ _ _ _ _ _ _ _ _ _ _ H ltac:(eapply and_left;eapply and_right;exact HL)).
 eapply (ArithmeticFusedRankOneBeta.reset _ S N _ _ _ _ A _ _ av bv);[exact M|exact (ArithmeticElementaryNormalTypeNaturality.ready _ _ _ HI)|exact RM|exact TU|exact HL].
Defined.
End ArithmeticFusedRankOneDependentApplication.
Print Assumptions ArithmeticFusedRankOneDependentApplication.complete.
Print Assumptions ArithmeticFusedRankOneDependentApplication.contract.
