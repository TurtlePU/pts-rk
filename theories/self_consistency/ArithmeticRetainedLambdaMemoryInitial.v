(** Install the smaller provenance from the actual original environment,
    before its worker observations are promoted to the compact worker. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticClauseAssignments ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedDestinationCarriers ArithmeticJointEnvironment
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticRetainedSourceOrigin ArithmeticRetainedLambdaMemory.
Module ArithmeticRetainedLambdaMemoryInitial.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Definition ready O P N:=And (conditions O) (And (ArithmeticTypingOffsetSetup.conditions P) (And (conditions N)
 (And (Le (syntax_bound O) (ArithmeticTypingOffsetParameters.src_bound P))
 (And (Le (normal_bound O) (ArithmeticTypingOffsetParameters.src_bound P))
 (And (Le (syntax_bound O) (syntax_bound N)) (Le (worker_bound O) (worker_bound N))))))).
Lemma ready_ren O P N f:rename_formula f (ready O P N)=ready (rename_parameters f O)
 (ArithmeticTypingOffsetParameters.rename_parameters f P) (rename_parameters f N).
Proof. unfold ready;cbn [rename_formula];rewrite !conditions_rename,ArithmeticTypingOffsetSetup.conditions_rename;reflexivity. Qed.
Definition value G S O P N r k C n D E i A u V
 (H:derives G (ready O P N))
 (NE:derives G (ArithmeticHereditaryNormalSyntax.environment O n E))
 (ROW:derives G (ArithmeticJointEnvironment.value S O O r k C n D E i A u V)):
 derives G (ArithmeticRetainedLambdaMemory.value O P N n D Zero E i u).
Proof.
 apply and_intro.
 - eapply (ArithmeticTypedDestinationCarriers.worker G O N ArithmeticHereditaryProgram.EnvGet [E;i;u]);
   [field H|field H|field H|field H|eapply and_left;exact ROW].
 - apply imp_intro;eapply ArithmeticRetainedSourceOrigin.initial_value;
   [apply under;field H|apply under;field H|apply under;field H|apply under;field H|
    apply under;exact NE|apply under;exact ROW].
Defined.
Definition witness G S O P N L r k C n D E i A
 (H:derives G (ready O P N))
 (NE:derives G (ArithmeticHereditaryNormalSyntax.environment O n E))
 (ROW:derives G (ArithmeticJointEnvironment.witness S O O L r k C n D E i A)):
 derives G (ArithmeticRetainedLambdaMemory.witness O P N L n D Zero E i).
Proof.
 pose proof (push 2 L G _ H) as h;unfold raise in h;rewrite ready_ren in h.
 pose proof (push 2 L G _ NE) as ne;unfold raise in ne;rewrite ArithmeticHereditaryNormalSyntax.environment_rename in ne.
 eapply (eliminate 2 L);[|exact ROW].
 unfold raise;rewrite ArithmeticRetainedLambdaMemory.witness_ren;cbn [rename_term].
 apply (ArithmeticRetainedLambdaMemory.introduce _ (up_parameters 2 O) (ArithmeticTypingOffsetParameters.up_parameters 2 P)
 (up_parameters 2 N) (up 2 L) (up 2 n) (up 2 D) Zero (up 2 E) (up 2 i) (Var 1)).
 - apply under;exact (ArithmeticClauseAssignments.variable_bound 2 L G 1 ltac:(lia)).
 - eapply (value _ (up_parameters 2 S));[relax h|relax ne|apply here].
Defined.
Definition construct G S O P N L r k C n D E
 (H:derives G (ready O P N))
 (EG:derives G (ArithmeticJointEnvironment.environment S O O L r k C n D E)):
 derives G (ArithmeticRetainedLambdaMemory.entries S O P N L n D Zero k C E).
Proof.
 pose proof (push 2 (syntax_bound S) G _ H) as h;unfold raise in h;rewrite ready_ren in h.
 pose proof (push 2 (syntax_bound S) G _ EG) as eg;unfold raise in eg;rewrite ArithmeticJointEnvironment.environment_rename in eg.
 unfold ArithmeticRetainedLambdaMemory.entries;apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
 eapply (witness _ (up_parameters 2 S));[relax h| |].
 - do 2 apply under;eapply and_left;eapply and_right;exact eg.
 - eapply ArithmeticJointEnvironment.use;
   [relax eg|apply under,here|apply here].
Defined.
End ArithmeticRetainedLambdaMemoryInitial.
Print Assumptions ArithmeticRetainedLambdaMemoryInitial.construct.
