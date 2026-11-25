(** Contract an actual generated function at rank one. The zero-rank row
    computes its body and dependent codomain. One carrier chosen before the
    identity witness is opened covers every resulting worker and typing fact. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedDestinationCarriers ArithmeticTypedReplacementSyntax ArithmeticTypedModelSyntax
 ArithmeticTypedSingleSetup ArithmeticTypedLiftSetup ArithmeticTypedSingleOperations ArithmeticTypingContext ArithmeticJointEnvironment ArithmeticBinaryConstructors
 ArithmeticCallSyntax ArithmeticNormalizedFacts ArithmeticCallBounds ArithmeticStructuralCallBounds ArithmeticFusedIdentityLimit ArithmeticFusedDataEnvironment ArithmeticFusedBetaReset ArithmeticFusedWorkerRow
 ArithmeticFusedWorkerStep ArithmeticFusedZeroSelection ArithmeticFusedZeroObserved ArithmeticFusedZeroVisibleBudget ArithmeticUniformRawReplacement.
Module ArithmeticFusedRankOneBeta.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition maximum_env n U:=binary GExtend (ArithmeticFusedIdentityLimit.bound n) U.
Definition inputs n t C U:=ArithmeticFusedZeroSelection.sum [n;Succ n;maximum_env n U;t;C].
Definition output n t C U:=ArithmeticUniformRawReplacement.size (inputs n t C U).
Definition worker O K n D (t:term) A (C:term) U:=ArithmeticFusedZeroObserved.ceiling O K (Succ n) (binary GExtend D A) n D (maximum_env n U) (ArithmeticFusedDataEnvironment.limit n D A U).
Definition expense O K n D Ann t A C U:=let B:=output n t C U in ArithmeticFusedZeroSelection.sum
 [worker O K n D t A C U;syntax_bound K;worker_bound K;
 ArithmeticFusedWorkerStep.sub Zero n t U B;ArithmeticFusedWorkerStep.sub Zero n C U B;ArithmeticFusedWorkerStep.app Zero n Ann t U B].
Definition room O K N n D Ann t A C U:=let E:=expense O K n D Ann t A C U in And (Le E (syntax_bound N)) (And (Le E (worker_bound N)) (Le E (normal_bound N))).
Lemma env_ren n U f:rename_term f (maximum_env n U)=maximum_env (rename_term f n) (rename_term f U).
Proof. unfold maximum_env;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticFusedIdentityLimit.bound_rename;reflexivity. Qed.
Lemma inputs_ren n t C U f:rename_term f (inputs n t C U)=inputs (rename_term f n) (rename_term f t) (rename_term f C) (rename_term f U).
Proof. unfold inputs;cbn [ArithmeticFusedZeroSelection.sum fold_right rename_term];rewrite env_ren;reflexivity. Qed.
Lemma output_ren n t C U f:rename_term f (output n t C U)=output (rename_term f n) (rename_term f t) (rename_term f C) (rename_term f U).
Proof. unfold output;rewrite ArithmeticUniformRawReplacement.size_rename,inputs_ren;reflexivity. Qed.
Lemma work_ren O K n D t A C U f:rename_term f (worker O K n D t A C U)=worker (rename_parameters f O) (rename_parameters f K)
 (rename_term f n) (rename_term f D) (rename_term f t) (rename_term f A) (rename_term f C) (rename_term f U).
Proof. unfold worker;rewrite ArithmeticFusedZeroObserved.ceiling_ren,ArithmeticBinaryConstructors.binary_rename,env_ren,ArithmeticFusedDataEnvironment.limit_rename;reflexivity. Qed.
Lemma expense_ren O K n D Ann t A C U f:rename_term f (expense O K n D Ann t A C U)=expense (rename_parameters f O) (rename_parameters f K)
 (rename_term f n) (rename_term f D) (rename_term f Ann) (rename_term f t) (rename_term f A) (rename_term f C) (rename_term f U).
Proof. unfold expense;cbn [ArithmeticFusedZeroSelection.sum fold_right rename_term];rewrite work_ren.
 unfold ArithmeticFusedWorkerStep.sub,ArithmeticFusedWorkerStep.app,ArithmeticHereditaryProgram.query;rewrite !ArithmeticCallSyntax.invoke_rename;
 cbn [map rename_term];rewrite output_ren,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma room_ren O K N n D Ann t A C U f:rename_formula f (room O K N n D Ann t A C U)=room (rename_parameters f O) (rename_parameters f K)
 (rename_parameters f N) (rename_term f n) (rename_term f D) (rename_term f Ann) (rename_term f t) (rename_term f A) (rename_term f C) (rename_term f U).
Proof. unfold room;cbn [rename_formula];rewrite expense_ren;reflexivity. Qed.
Definition finish G N B n D Ann t A C E U (MN:derives G (conditions N)) (HG:derives G (ArithmeticFusedWorkerStep.guards N B Zero n Ann t C U))
 (HP:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) ArithmeticHereditaryProgram.Push [Zero;n;U;E]))
 (Z:derives G (ArithmeticTypedReplacementSyntax.result N N B (worker_bound N) (worker_table N) Zero (Succ n) (binary GExtend D A) n D E t C)):
 derives G (ArithmeticFusedWorkerStep.completed N B Zero n D Ann t C U).
Proof. pose proof (push 2 B G _ MN) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 B G _ HG) as PG;unfold raise in PG;rewrite ArithmeticFusedWorkerStep.guards_rename in PG.
 pose proof (push 2 B G _ HP) as PP;unfold raise in PP;rewrite ArithmeticHereditaryFacts.fact_rename in PP;cbn [map rename_term] in PP.
 eapply (eliminate 2 B);[|exact Z];unfold raise;rewrite ArithmeticFusedWorkerStep.completed_rename.
 eapply (ArithmeticFusedWorkerStep.from_outputs _ (up_parameters 2 N) (up_parameters 2 N) _ _ _ _ _ _ (up 2 A) _ (up 2 E) _ (Var 1) (Var 0));
 [apply under;exact PM|apply under;exact PG|apply under;exact PP|apply under;exact (ArithmeticClauseAssignments.variable_bound 2 B G 1 ltac:(lia))|
 apply under;exact (ArithmeticClauseAssignments.variable_bound 2 B G 0 ltac:(lia))|apply here]. Defined.
Definition concrete G O K N n D Ann t A C U e (MO:derives G (conditions O)) (MK:derives G (conditions K)) (MN:derives G (conditions N))
 (F:derives G (room O K N n D Ann t A C U)) (WF:derives G (ArithmeticFusedWorkerRow.wf K n D))
 (TY:derives G (typing O (Succ n) (binary GExtend D A) t C)) (NF:derives G (ArithmeticHereditaryNormalSyntax.normal O (Succ n) t))
 (BE:derives G (Le e (maximum_env n U)))
 (HP:derives G (ArithmeticHereditaryFacts.fact (worker_table K) (Succ (worker_bound K)) ArithmeticHereditaryProgram.Push [Zero;n;U;e]))
 (EG:derives G (ArithmeticJointEnvironment.environment O K K (ArithmeticFusedDataEnvironment.limit n D A U) Zero (Succ n) (binary GExtend D A) n D e)):
 derives G (ArithmeticFusedWorkerStep.completed N (output n t C U) Zero n D Ann t C U).
Proof.
 pose proof (and_left _ _ _ F) as FS. pose proof (and_left _ _ _ (and_right _ _ _ F)) as FW. pose proof (and_right _ _ _ (and_right _ _ _ F)) as FN.
 assert (old:derives G (ArithmeticFusedZeroObserved.room O K N (Succ n) (binary GExtend D A) n D (maximum_env n U) (ArithmeticFusedDataEnvironment.limit n D A U))).
 { apply and_intro;[eapply transitive;[|exact FW]|apply and_intro;[eapply transitive;[|exact FS]|eapply transitive;[|exact FN]]];unfold expense;ArithmeticFusedZeroSelection.pick. }
 pose proof (ArithmeticFusedZeroObserved.within G O K N (Succ n) (binary GExtend D A) n D (maximum_env n U) _ e t C MO MK MN BE old WF TY NF EG) as R.
 apply (finish G N _ n D Ann t A C e U MN).
 - apply and_intro;[eapply transitive;[|exact FW]|apply and_intro;eapply transitive;[|exact FW| |exact FW]];unfold expense;ArithmeticFusedZeroSelection.pick.
 - eapply (ArithmeticTypedDestinationCarriers.worker G K N ArithmeticHereditaryProgram.Push [Zero;n;U;e]);[exact MK|exact MN|
 eapply transitive;[|exact FS];unfold expense;ArithmeticFusedZeroSelection.pick|eapply transitive;[|exact FW];unfold expense;ArithmeticFusedZeroSelection.pick|exact HP].
 - eapply (ArithmeticFusedZeroVisibleBudget.shrink G O K N _ (inputs n t C U));[|exact R].
   apply and_intro;[exact MO|apply and_intro;[exact MK|apply and_intro;[exact MN|apply and_intro;[exact TY|apply and_intro;[eapply and_left;exact EG|]]]]].
   unfold ArithmeticFusedZeroVisibleBudget.fields;apply and_intro;[unfold inputs;ArithmeticFusedZeroSelection.pick|apply and_intro;[unfold inputs;ArithmeticFusedZeroSelection.pick|]].
   apply and_intro;[eapply transitive;[exact BE|unfold inputs;ArithmeticFusedZeroSelection.pick]|apply and_intro;unfold inputs;ArithmeticFusedZeroSelection.pick].
Defined.
Definition at_environment G H N n D Ann t A C U (HM:derives G (ArithmeticTypedSingleSetup.conditions H)) (MN:derives G (conditions N))
 (F:derives G (room (ArithmeticTypedSingleSetup.new_source H) (ArithmeticTypedSingleSetup.target H) N n D Ann t A C U))
 (TU:derives G (typing (ArithmeticTypedSingleSetup.source H) n D U A))
 (TY:derives G (typing (ArithmeticTypedSingleSetup.new_source H) (Succ n) (binary GExtend D A) t C))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.normal (ArithmeticTypedSingleSetup.new_source H) (Succ n) t))
 (E:derives G (ArithmeticFusedBetaReset.result H Zero n D A U)):
 derives G (ArithmeticFusedWorkerStep.completed N (output n t C U) Zero n D Ann t C U).
Proof.
 pose (O:=ArithmeticTypedSingleSetup.new_source H). pose (K:=ArithmeticTypedSingleSetup.target H).
 pose proof (ArithmeticTypedSingleSetup.models G H HM) as LH.
 pose proof (ArithmeticTypedLiftSetup.new_source_model _ _ LH) as MO. pose proof (ArithmeticTypedLiftSetup.new_target_model _ _ LH) as MK.
 pose proof (ArithmeticTypedSingleOperations.target_typing G H n D U A HM TU) as T.
 pose proof (ArithmeticTypingContext.typing_context G _ _ _ _ n D U A (normal_model _ _ MK) T) as WF.
 eapply ex_elim;[exact E|].
 match goal with |-derives ?J _=>assert (mv:forall X,derives G X->derives J (shift_formula X)) by (intros X XH;apply under,renaming;exact XH) end.
 unfold shift_formula;rewrite ArithmeticFusedWorkerStep.completed_rename,output_ren.
 eapply (concrete _ (rename_parameters Datatypes.S O) (rename_parameters Datatypes.S K) _ (shift_term n) (shift_term D) (shift_term Ann)
 (shift_term t) (shift_term A) (shift_term C) (shift_term U) (binary GExtend (Var 0) (shift_term U))).
 - rewrite <-conditions_rename;exact (mv _ MO).
 - rewrite <-conditions_rename;exact (mv _ MK).
 - rewrite <-conditions_rename;exact (mv _ MN).
 - rewrite <-room_ren;exact (mv _ F).
 - pose proof (mv _ WF) as W;unfold shift_formula,ArithmeticNormalizedFacts.fact in W;rewrite ArithmeticCheckerFacts.fact_rename in W;exact W.
 - pose proof (mv _ TY) as V;unfold shift_formula in V;rewrite typing_rename,ArithmeticBinaryConstructors.binary_rename in V;exact V.
 - pose proof (mv _ NF) as V;unfold shift_formula in V;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in V;exact V.
 - unfold maximum_env,binary,unary;apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone;[eapply and_left;eapply and_right;apply here|apply reflexive]].
 - eapply and_left;do 2 eapply and_right;apply here.
 - do 3 eapply and_right;apply here.
Defined.
Definition reset G H N n D Ann t A C U av bv (HM:derives G (ArithmeticTypedSingleSetup.conditions H)) (MN:derives G (conditions N))
 (F:derives G (room (ArithmeticTypedSingleSetup.new_source H) (ArithmeticTypedSingleSetup.target H) N n D Ann t A C U))
 (TU:derives G (typing (ArithmeticTypedSingleSetup.source H) n D U A))
 (HL:derives G (ArithmeticFusedBetaReset.lower H Zero n D Ann t A C U av bv)):
 derives G (ArithmeticFusedWorkerStep.completed N (output n t C U) Zero n D Ann t C U).
Proof.
 eapply (at_environment G H N n D Ann t A C U HM MN F TU);unfold ArithmeticFusedBetaReset.lower in HL;
 repeat first [exact HL|exact (and_left _ _ _ HL)|apply and_right in HL].
Defined.
End ArithmeticFusedRankOneBeta.
Print Assumptions ArithmeticFusedRankOneBeta.reset.
