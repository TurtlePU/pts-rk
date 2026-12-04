(** The generated body of a rank-one contraction uses the proved rank-zero
    typing induction. Read its worker and typing facts in the enclosing
    observer, preserving both actual replacements and their data bounds. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBinaryConstructors ArithmeticRelativeModelCarrier ArithmeticNormalizedProgram ArithmeticCheckerFacts ArithmeticCheckerProgram
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedEnvironmentCarrier ArithmeticTypedDestinationCarriers ArithmeticTypedReplacementSyntax ArithmeticFusedWorkerStep
 ArithmeticFusedZeroTypedApplication ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameActions ArithmeticFusedZeroFrameLeaves
 ArithmeticFusedZeroFrameProvider ArithmeticFusedZeroInitialFrame ArithmeticJointEnvironment ArithmeticTypedModelSyntax ArithmeticFusedZeroBinderBudget
 ArithmeticFusedTerminalEnvironment ArithmeticNumericEnvelopes ArithmeticFusedWorkerRow ArithmeticFusedIdentityLimit ArithmeticFusedBetaReset ArithmeticFusedDataEnvironment.
Module ArithmeticFusedZeroReset.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves
 ArithmeticFusedZeroFrameProvider.ArithmeticFusedZeroFrameProvider.
Definition observation W Q N:=And (conditions W) (And (conditions Q) (And (conditions N)
 (And (Le (syntax_bound W) (syntax_bound N)) (And (Le (worker_bound W) (worker_bound N))
 (And (Le (syntax_bound Q) (syntax_bound N)) (Le (normal_bound Q) (normal_bound N))))))).
Lemma observation_ren W Q N f:rename_formula f (observation W Q N)=observation (rename_parameters f W) (rename_parameters f Q) (rename_parameters f N).
Proof. unfold observation;cbn [rename_formula];rewrite !conditions_rename;reflexivity. Qed.
Definition point G S W Q N r k C n D E t A u V (M:derives G (observation W Q N))
 (H:derives G (ArithmeticFusedZeroTypedApplication.point S W Q r k C n D E t A u V)):
 derives G (ArithmeticFusedZeroTypedApplication.point S N N r k C n D E t A u V).
Proof.
 pose proof (and_left _ _ _ M) as MW. pose proof (and_left _ _ _ (and_right _ _ _ M)) as MQ.
 do 2 eapply and_right in M. pose proof (and_left _ _ _ M) as MN.
 eapply and_right in M. pose proof (and_left _ _ _ M) as SW.
 eapply and_right in M. pose proof (and_left _ _ _ M) as CW.
 eapply and_right in M. pose proof (and_left _ _ _ M) as SQ. pose proof (and_right _ _ _ M) as CQ.
 apply and_intro.
 - eapply (ArithmeticTypedDestinationCarriers.worker _ W N ArithmeticHereditaryProgram.Replace [r;n;E;t;u]);[exact MW|exact MN|exact SW|exact CW|eapply and_left;exact H].
 - apply and_intro.
   + eapply (ArithmeticTypedDestinationCarriers.worker _ W N ArithmeticHereditaryProgram.Replace [r;n;E;A;V]);[exact MW|exact MN|exact SW|exact CW|eapply and_left;eapply and_right;exact H].
   + apply and_intro;[eapply (ArithmeticTypedEnvironmentCarrier.typing_inclusion _ Q N);[exact MQ|exact MN|exact SQ|exact CQ|eapply and_left;do 2 eapply and_right;exact H]|].
     apply and_intro;[|do 4 eapply and_right;exact H].
     eapply (ArithmeticRelativeModelCarrier.two_model_fact _ _ _ _ _ _ _ _ _ ArithmeticNormalizedProgram.Normal [n;u]);
     [exact CQ|exact SQ|exact (original_model _ _ MQ)|exact (original_model _ _ MN)|exact (normal_model _ _ MQ)|exact (normal_model _ _ MN)|eapply and_left;do 3 eapply and_right;exact H].
Defined.
Definition complete G F N B n D Ann t A C E U
 (M:derives G (observation (terminal F) (destination F) N)) (L:derives G (Le (width F) B))
 (HG:derives G (ArithmeticFusedWorkerStep.guards N B Zero n Ann t C U))
 (HP:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) ArithmeticHereditaryProgram.Push [Zero;n;U;E]))
 (Z:derives G (result F (Succ n) (binary GExtend D A) t C n D E)):
 derives G (ArithmeticFusedWorkerStep.completed N B Zero n D Ann t C U).
Proof.
 pose proof (push 2 (width F) G _ M) as PM;unfold raise in PM;rewrite observation_ren in PM.
 pose proof (push 2 (width F) G _ HG) as PG;unfold raise in PG;rewrite ArithmeticFusedWorkerStep.guards_rename in PG.
 pose proof (push 2 (width F) G _ HP) as PP;unfold raise in PP;rewrite ArithmeticHereditaryFacts.fact_rename in PP;cbn [map rename_term] in PP.
 pose proof (push 2 (width F) G _ L) as PL;unfold raise in PL;cbn [rename_formula] in PL.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2 (width F));[|exact Z].
 unfold raise;rewrite ArithmeticFusedWorkerStep.completed_rename.
 eapply (ArithmeticFusedWorkerStep.from_outputs _ (up_parameters 2 (classes F)) (up_parameters 2 N) _ _ _ _ _ _ (up 2 A) _ (up 2 E) _ (Var 1) (Var 0)).
 - apply under;eapply and_left;do 2 eapply and_right;exact PM.
 - apply under;exact PG.
 - apply under;exact PP.
 - apply under;eapply transitive;[exact (ArithmeticClauseAssignments.variable_bound 2 (width F) G 1 ltac:(lia))|exact PL].
 - apply under;eapply transitive;[exact (ArithmeticClauseAssignments.variable_bound 2 (width F) G 0 ltac:(lia))|exact PL].
 - eapply (point _ _ (up_parameters 2 (terminal F)) (up_parameters 2 (destination F)));[apply under;exact PM|].
   apply here.
Defined.
Definition body (a:nat->term) n D A i:=match i with 4=>Succ n|5=>binary GExtend D A|6=>n|7=>D|_=>a i end.
Section AtBody.
Variables (G:list formula) (O S K N:parameters) (a:nat->term) (n D Ann t A C U E L B:term).
Let b:=body a n D A. Let F:=layout O S b.
Variables (M:ready G F) (H:supplied G O S b).
Definition contract W R V J I (MK:derives G (conditions K))
 (CS:derives G (Le (syntax_bound K) (a 12))) (CN:derives G (Le (normal_bound K) (a 12)))
 (MW:derives G (ArithmeticTypedModelSyntax.point W R V J I))
 (WC:derives G (ArithmeticFusedTerminalEnvironment.covers K (ArithmeticTypedModelSyntax.instance W R V J I)))
 (LG:derives G (Le (ArithmeticNumericEnvelopes.ambient (ArithmeticFusedZeroInitialFrame.log_start W (binary GExtend D A) D)) (a 1)))
 (BC:derives G (Le (ArithmeticTypedModelSyntax.model_limit W) (a 0)))
 (RE:derives G (Le (ArithmeticFusedZeroBinderBudget.seed (a 3) (a 2)) W))
 (BK:derives G (Le (Succ n) (a 3))) (BE:derives G (Le E (a 3))) (BL:derives G (Le L W))
 (TS:forall x,In x [R;V;J;I]->derives G (Le x (a 8)))
 (TY:derives G (typing O (Succ n) (binary GExtend D A) t C)) (NF:derives G (ArithmeticHereditaryNormalSyntax.normal O (Succ n) t))
 (EG:derives G (ArithmeticJointEnvironment.environment O K K L Zero (Succ n) (binary GExtend D A) n D E))
 (ON:derives G (observation (terminal F) (destination F) N)) (BW:derives G (Le (width F) B))
 (HG:derives G (ArithmeticFusedWorkerStep.guards N B Zero n Ann t C U))
 (PP:derives G (Le (syntax_bound K) (syntax_bound N))) (PW:derives G (Le (worker_bound K) (worker_bound N)))
 (HP:derives G (ArithmeticHereditaryFacts.fact (worker_table K) (Succ (worker_bound K)) ArithmeticHereditaryProgram.Push [Zero;n;U;E])):
 derives G (ArithmeticFusedWorkerStep.completed N B Zero n D Ann t C U).
Proof.
 pose proof (ArithmeticFusedTerminalEnvironment.environment G O K (ArithmeticTypedModelSyntax.instance W R V J I) K L Zero _ _ _ _ _ MK
 (ArithmeticTypedModelSyntax.ready _ _ _ _ _ _ MW) WC EG) as EY.
 apply (complete G F N B n D Ann t A C E U ON BW HG).
 - eapply (ArithmeticTypedDestinationCarriers.worker _ K N ArithmeticHereditaryProgram.Push [Zero;n;U;E]);[exact MK|eapply and_left;do 2 eapply and_right;exact ON|exact PP|exact PW|exact HP].
 - eapply (ArithmeticFusedZeroInitialFrame.total G O S K b M H W R V J I L E t C);[exact MK|exact CS|exact CN|exact MW|exact LG|exact BC|exact RE|exact BK|
 eapply ArithmeticCallBounds.forget_successor;exact BK|exact BE|exact BL|exact EY|exact TS|exact TY|exact NF].
Defined.
End AtBody.
End ArithmeticFusedZeroReset.
Print Assumptions ArithmeticFusedZeroReset.complete.
Print Assumptions ArithmeticFusedZeroReset.contract.
