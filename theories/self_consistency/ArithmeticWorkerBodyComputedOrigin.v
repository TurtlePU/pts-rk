(** Recover the actual function and classifier from a previous application
    whose beta used the bottom worker rank. The previous completed packet
    can have the full output envelope; the recovered data depend only on the
    earlier body, codomain and argument. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticFactTransport ArithmeticHereditaryFacts ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedWorkerStep ArithmeticHereditaryFunctionality ArithmeticTypingFunctionality ArithmeticBinaryConstructors
 ArithmeticSubstitutionModelRecovery ArithmeticWorkerBodyZeroOutputs ArithmeticWorkerBodySiblingOrigin ArithmeticTermTowerBounds
 ArithmeticWorkerBodyReserve ArithmeticWorkerBodyHeads ArithmeticTowerSyntax ArithmeticBoundedDigits.
Module ArithmeticWorkerBodyComputedOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyZeroOutputs.ArithmeticWorkerBodyZeroOutputs.

Definition observed G N n D Ann t C u v V F A
 (M:derives G (conditions N)) (P:derives G (ArithmeticFusedWorkerStep.value N Zero n D Ann t C u v V))
 (app:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) ArithmeticHereditaryProgram.Apply
  [Succ Zero;n;binary TLam Ann t;u;F])) (type:derives G (typing N n D F A)) :
 derives G (And (Eq v F) (Eq V A)).
Proof.
 pose proof (ArithmeticHereditaryFunctionality.apply_unique G (ArithmeticWorkerBodySiblingOrigin.frame N) (Succ Zero) n _ u v F
  (ArithmeticWorkerBodySiblingOrigin.functional _ _ M) (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ P))) app) as same.
 apply and_intro;[exact same|].
 eapply (ArithmeticTypingFunctionality.type_unique G (normal_bound N) (syntax_bound N) (syntax_table N) (normal_table N) n D F V A);
 [exact (original_model _ _ M)|exact (normal_model _ _ M)| |exact type].
 eapply ArithmeticFactTransport.transport;[|eapply and_left;do 3 eapply and_right;exact P].
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact same|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition actual G N n D Ann t C u F A w B
 (M:derives G (conditions N)) (BD:derives G (data (syntax_bound N) (syntax_table N) w n t u))
 (CD:derives G (data (syntax_bound N) (syntax_table N) w n C u))
 (packet:derives G (ArithmeticFusedWorkerStep.completed N B Zero n D Ann t C u))
 (app:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) ArithmeticHereditaryProgram.Apply
  [Succ Zero;n;binary TLam Ann t;u;F])) (type:derives G (typing N n D F A)) :
 derives G (And (Le F (ArithmeticSubstitutionModelRecovery.size w)) (Le A (ArithmeticSubstitutionModelRecovery.size w))).
Proof.
 pose proof (push 2 B G _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 B G _ BD) as PB;unfold raise in PB;rewrite data_rename in PB.
 pose proof (push 2 B G _ CD) as PC;unfold raise in PC;rewrite data_rename in PC.
 pose proof (push 2 B G _ app) as PA;unfold raise in PA;rewrite ArithmeticHereditaryFacts.fact_rename in PA;cbn [map rename_term] in PA;
 rewrite ArithmeticBinaryConstructors.binary_rename in PA.
 pose proof (push 2 B G _ type) as PY;unfold raise in PY;rewrite typing_rename in PY.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2 B);[|exact packet].
 unfold raise;cbn [rename_formula];rewrite ArithmeticSubstitutionModelRecovery.size_rename.
 match goal with |-derives (?K::?Ctx) _=>
  pose proof (observed _ (up_parameters 2 N) (up 2 n) (up 2 D) (up 2 Ann) (up 2 t) (up 2 C) (up 2 u)
    (Var 1) (Var 0) (up 2 F) (up 2 A) (under _ _ _ PM) (here Ctx K) (under _ _ _ PA) (under _ _ _ PY)) as matched;
  assert (modelsN:derives (K::Ctx) (models (syntax_bound (up_parameters 2 N)) (syntax_table (up_parameters 2 N))
    (worker_bound (up_parameters 2 N)) (worker_table (up_parameters 2 N)))) by
    (apply and_intro;[apply original_model|apply worker_model];relax PM) end.
 apply and_intro.
 - eapply left_equality;[eapply and_left;exact matched|]. eapply single;[exact modelsN|relax PB|eapply and_left;apply here].
 - eapply left_equality;[eapply and_right;exact matched|]. eapply single;[exact modelsN|relax PC|eapply and_left;eapply and_right;apply here].
Defined.
End ArithmeticWorkerBodyComputedOrigin.
Print Assumptions ArithmeticWorkerBodyComputedOrigin.actual.
