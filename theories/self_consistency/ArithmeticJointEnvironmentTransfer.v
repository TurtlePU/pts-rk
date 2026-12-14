(** Reuse existing typed environments and enlarge only destination typing.
    The worker model, table and field envelope are unchanged by export. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping
 ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticJointEnvironment ArithmeticJointApplicationAssembly.
Module ArithmeticJointEnvironmentTransfer.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.

Definition from_entry G P N r k C n D E i A u
 (HG:derives G (get N E i u))
 (HE:derives G (entry P N r k C n D E A u)) :
 derives G (ArithmeticJointEnvironment.witness P N N (worker_bound N) r k C n D E i A).
Proof.
 pose proof (renaming _ _ S HG) as PG;rewrite get_rename in PG.
 pose proof (renaming _ _ S (and_right _ _ _ HE)) as PH;
 cbn [rename_formula] in PH;rewrite lambda_rename,classified_rename in PH.
 eapply ex_elim;[exact (and_left _ _ _ HE)|].
 unfold shift_formula;rewrite ArithmeticJointEnvironment.witness_rename.
 eapply (ArithmeticJointEnvironment.witness_intro _ (rename_parameters S P) (rename_parameters S N)
  (rename_parameters S N) (shift_term (worker_bound N)) (shift_term r) (shift_term k) (shift_term C)
  (shift_term n) (shift_term D) (shift_term E) (shift_term i) (shift_term A) (shift_term u) (Var 0)).
 - apply reflects;exact (field_bound _ _ _ (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvGet)
    [shift_term E;shift_term i;shift_term u] 2 (under _ _ _ PG)).
 - eapply and_left;apply here.
 - apply under;exact PG.
 - eapply and_left;eapply and_right;apply here.
 - eapply and_right;eapply and_right;apply here.
 - apply under;exact PH.
Defined.

Definition from_witness G P N r k C n D E i A
 (HE:derives G (witness P N r k C n D E i A)) :
 derives G (ArithmeticJointEnvironment.witness P N N (worker_bound N) r k C n D E i A).
Proof.
 eapply ex_elim;[exact HE|].
 unfold shift_formula;rewrite ArithmeticJointEnvironment.witness_rename.
 eapply (from_entry _ (rename_parameters S P) (rename_parameters S N) (shift_term r)
  (shift_term k) (shift_term C) (shift_term n) (shift_term D) (shift_term E)
  (shift_term i) (shift_term A) (Var 0));
 [eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
Defined.

Definition from_ordinary G P N r k C n D E
 (HE:derives G (environment P N r k C n D E)) :
 derives G (ArithmeticJointEnvironment.environment P N N (worker_bound N) r k C n D E).
Proof.
 apply and_intro;[eapply and_left;exact HE|apply and_intro;[eapply and_left;eapply and_right;exact HE|]].
 pose proof (push 2 (syntax_bound P) G _ HE) as PE;unfold raise in PE;rewrite environment_rename in PE.
 apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
 eapply (from_witness _ (up_parameters 2 P) (up_parameters 2 N) (up 2 r) (up 2 k) (up 2 C)
  (up 2 n) (up 2 D) (up 2 E) (Var 1) (Var 0)).
 eapply ArithmeticTypedEnvironment.use;[apply under,under;exact PE|apply under,here|apply here].
Defined.

Definition witness_typing G P N Q J L r k C n D E i A
 (MQ:derives G (conditions Q)) (MJ:derives G (conditions J))
 (CB:derives G (Le (syntax_bound Q) (syntax_bound J)))
 (CN:derives G (Le (normal_bound Q) (normal_bound J)))
 (HE:derives G (ArithmeticJointEnvironment.witness P N Q L r k C n D E i A)) :
 derives G (ArithmeticJointEnvironment.witness P N J L r k C n D E i A).
Proof.
 pose proof (push 2 L G _ MQ) as PQ;unfold raise in PQ;rewrite conditions_rename in PQ.
 pose proof (push 2 L G _ MJ) as PJ;unfold raise in PJ;rewrite conditions_rename in PJ.
 pose proof (push 2 L G _ CB) as PB;unfold raise in PB;cbn [rename_formula] in PB.
 pose proof (push 2 L G _ CN) as PN;unfold raise in PN;cbn [rename_formula] in PN.
 unfold ArithmeticJointEnvironment.witness in *.
 eapply ArithmeticBoundedBlockMapping.map_block;[|exact HE].
 unfold ArithmeticJointEnvironment.value.
 apply and_intro;[eapply and_left;apply here|apply and_intro;[eapply and_left;eapply and_right;apply here|apply and_intro;[|do 3 eapply and_right;apply here]]].
 exact (ArithmeticJointApplicationAssembly.normal_fact _ (up_parameters 2 Q) (up_parameters 2 J)
  ArithmeticNormalizedProgram.Typing [up 2 n;up 2 D;Var 1;Var 0]
  (under _ _ _ PQ) (under _ _ _ PJ) (under _ _ _ PB) (under _ _ _ PN)
  (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (here _ _))))).
Defined.

Definition typing_export G P N Q J L r k C n D E
 (MQ:derives G (conditions Q)) (MJ:derives G (conditions J))
 (CB:derives G (Le (syntax_bound Q) (syntax_bound J)))
 (CN:derives G (Le (normal_bound Q) (normal_bound J)))
 (HE:derives G (ArithmeticJointEnvironment.environment P N Q L r k C n D E)) :
 derives G (ArithmeticJointEnvironment.environment P N J L r k C n D E).
Proof.
 apply and_intro;[eapply and_left;exact HE|apply and_intro;[eapply and_left;eapply and_right;exact HE|]].
 pose proof (push 2 (syntax_bound P) G _ MQ) as PQ;unfold raise in PQ;rewrite conditions_rename in PQ.
 pose proof (push 2 (syntax_bound P) G _ MJ) as PJ;unfold raise in PJ;rewrite conditions_rename in PJ.
 pose proof (push 2 (syntax_bound P) G _ CB) as PB;unfold raise in PB;cbn [rename_formula] in PB.
 pose proof (push 2 (syntax_bound P) G _ CN) as PN;unfold raise in PN;cbn [rename_formula] in PN.
 pose proof (push 2 (syntax_bound P) G _ HE) as PE;unfold raise in PE;rewrite ArithmeticJointEnvironment.environment_rename in PE.
 apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
 eapply (witness_typing _ (up_parameters 2 P) (up_parameters 2 N) (up_parameters 2 Q) (up_parameters 2 J)
  (up 2 L) (up 2 r) (up 2 k) (up 2 C) (up 2 n) (up 2 D) (up 2 E) (Var 1) (Var 0));
 [apply under,under;exact PQ|apply under,under;exact PJ|apply under,under;exact PB|apply under,under;exact PN|].
 eapply (ArithmeticJointEnvironment.use _ (up_parameters 2 P) (up_parameters 2 N) (up_parameters 2 Q)
  (up 2 L) (up 2 r) (up 2 k) (up 2 C) (up 2 n) (up 2 D) (up 2 E) (Var 1) (Var 0));
 [apply under,under;exact PE|apply under,here|apply here].
Defined.
End ArithmeticJointEnvironmentTransfer.
Print Assumptions ArithmeticJointEnvironmentTransfer.from_ordinary.
Print Assumptions ArithmeticJointEnvironmentTransfer.typing_export.
