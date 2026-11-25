(** Scoped, normal binder lift in the exact recursive worker model. The
    output witness and the additional constructor capacity use only input data. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticCallBounds ArithmeticStructuralCallBounds ArithmeticBinaryConstructors
 ArithmeticArgumentPruning ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormalOperations
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSort ArithmeticNumericConstructors ArithmeticScopeConstructors
 ArithmeticEnvironmentShiftBounds ArithmeticEnvironmentShiftSyntax ArithmeticLiftedEnvironmentSyntax
 ArithmeticNormalEnvironmentConstructors ArithmeticFixedEnvironmentShift.
Module ArithmeticFixedEnvironmentLift.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition output_bound n k E:=Exp (ArithmeticEnvironmentShiftBounds.exponent
 (ArithmeticFixedEnvironmentShift.source_limit n k E) (ArithmeticFixedEnvironmentShift.seed n k E) E).
Definition head_limit n k E:=ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope
 [Succ n;Succ k;ArithmeticLiftedEnvironmentSyntax.lifted (output_bound n k E)].
Definition point N n k E F:=And
 (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) ArithmeticHereditaryProgram.EnvShift [E;F])
 (And (scoped N (Succ n) (Succ k) (ArithmeticLiftedEnvironmentSyntax.lifted F))
 (ArithmeticHereditaryNormalSyntax.environment N (Succ n) (ArithmeticLiftedEnvironmentSyntax.lifted F))).
Definition result N n k E:=BEx (output_bound n k E)
 (point (rename_parameters S N) (shift_term n) (shift_term k) (shift_term E) (Var 0)).
Lemma output_bound_rename n k E rho : rename_term rho (output_bound n k E)=output_bound (rename_term rho n) (rename_term rho k) (rename_term rho E).
Proof. unfold output_bound;cbn [rename_term];rewrite ArithmeticEnvironmentShiftBounds.exponent_rename,
 ArithmeticFixedEnvironmentShift.source_limit_rename,ArithmeticFixedEnvironmentShift.seed_rename;reflexivity. Qed.
Lemma output_bound_subst n k E sigma : subst_term sigma (output_bound n k E)=output_bound (subst_term sigma n) (subst_term sigma k) (subst_term sigma E).
Proof. unfold output_bound;cbn [subst_term];rewrite ArithmeticEnvironmentShiftBounds.exponent_subst,
 ArithmeticFixedEnvironmentShift.source_limit_subst,ArithmeticFixedEnvironmentShift.seed_subst;reflexivity. Qed.
Lemma head_limit_rename n k E rho : rename_term rho (head_limit n k E)=head_limit (rename_term rho n) (rename_term rho k) (rename_term rho E).
Proof. unfold head_limit,ArithmeticHereditaryProgram.query;rewrite invoke_rename;cbn [map rename_term];
 rewrite ArithmeticLiftedEnvironmentSyntax.lifted_rename,output_bound_rename;reflexivity. Qed.
Lemma head_limit_subst n k E sigma : subst_term sigma (head_limit n k E)=head_limit (subst_term sigma n) (subst_term sigma k) (subst_term sigma E).
Proof. unfold head_limit,ArithmeticHereditaryProgram.query;rewrite invoke_subst;cbn [map subst_term];
 rewrite ArithmeticLiftedEnvironmentSyntax.lifted_subst,output_bound_subst;reflexivity. Qed.
Lemma point_bounded N n k E F : bounded (point N n k E F).
Proof. apply bounded_and;[apply ArithmeticHereditaryFacts.fact_bounded|apply bounded_and;
 [apply scoped_bounded|apply ArithmeticHereditaryNormalSyntax.environment_bounded]]. Qed.
Lemma result_bounded N n k E : bounded (result N n k E).
Proof. apply bounded_ex,point_bounded. Qed.
Lemma point_rename N n k E F rho : rename_formula rho (point N n k E F)=point
 (rename_parameters rho N) (rename_term rho n) (rename_term rho k) (rename_term rho E) (rename_term rho F).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticHereditaryFacts.fact_rename,scoped_rename,
 ArithmeticHereditaryNormalSyntax.environment_rename;cbn [map rename_term];rewrite ArithmeticLiftedEnvironmentSyntax.lifted_rename;reflexivity. Qed.
Lemma point_subst N n k E F sigma : subst_formula sigma (point N n k E F)=point
 (subst_parameters sigma N) (subst_term sigma n) (subst_term sigma k) (subst_term sigma E) (subst_term sigma F).
Proof. unfold point,ArithmeticHereditaryFacts.fact;cbn [subst_formula];rewrite ArithmeticCheckerFacts.fact_subst,scoped_subst,
 ArithmeticHereditaryNormalSyntax.environment_subst;cbn [map subst_term];rewrite ArithmeticLiftedEnvironmentSyntax.lifted_subst;reflexivity. Qed.
Lemma result_rename N n k E rho : rename_formula rho (result N n k E)=result
 (rename_parameters rho N) (rename_term rho n) (rename_term rho k) (rename_term rho E).
Proof. unfold result,BEx;cbn [rename_formula];rewrite point_rename,
 parameters_shift,!rename_shift,output_bound_rename;reflexivity. Qed.

Definition from_shift G N n k E F
 (MN:derives G (conditions N))
 (NE:derives G (ArithmeticHereditaryNormalSyntax.environment N n E))
 (HC:derives G (Le (head_limit n k E) (worker_bound N)))
 (BF:derives G (Le F (output_bound n k E)))
 (HS:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) ArithmeticHereditaryProgram.EnvShift [E;F]))
 (SF:derives G (scoped N (Succ n) k F)) : derives G (point N n k E F).
Proof.
 assert (HP:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope
  [Succ n;Succ k;ArithmeticLiftedEnvironmentSyntax.lifted F]) (worker_bound N))).
 { eapply transitive;[|exact HC];unfold head_limit,ArithmeticHereditaryProgram.query,invoke.
   apply pair_monotone;[apply reflexive|];do 2 (apply pair_monotone;[apply reflexive|]).
   apply pair_monotone;[|apply reflexive];unfold ArithmeticLiftedEnvironmentSyntax.lifted,binary,unary.
   apply pair_monotone;[apply reflexive|apply pair_monotone;[exact BF|apply reflexive]]. }
 pose proof (ArithmeticHereditaryNormalOperations.root_field G N ArithmeticHereditaryProgram.EnvScope
  [Succ n;Succ k;ArithmeticLiftedEnvironmentSyntax.lifted F] 0 HP) as BN.
 pose proof (ArithmeticHereditaryNormalOperations.root_field G N ArithmeticHereditaryProgram.EnvScope
  [Succ n;Succ k;ArithmeticLiftedEnvironmentSyntax.lifted F] 2 HP) as BL.
 assert (BV:derives G (Le (unary TVar (nc 0)) (worker_bound N))).
 { eapply transitive;[apply forget_successor,second_bound|exact BL]. }
 assert (NZ:derives G (fact (syntax_table N) (Succ (syntax_bound N)) Natural [nc 0;Zero])).
 { apply ArithmeticNumericConstructors.zero;[exact (original_model G N MN)|eapply and_left;exact (capacities G N MN)]. }
 assert (SV:derives G (fact (syntax_table N) (Succ (syntax_bound N)) Scope [Succ n;unary TVar (nc 0)])).
 { eapply (ArithmeticScopeConstructors.leaf _ true _ _ _ _ Zero);
   [exact (original_model G N MN)|exact NZ|apply successor_monotone,zero|
    exact (ArithmeticTypedSort.scope_head G N (Succ n) (unary TVar (nc 0)) MN BN BV)]. }
 apply and_intro;[exact HS|apply and_intro].
 - exact (ArithmeticHereditaryConstructors.scope_extension G _ _ _ _ (Succ n) k F (unary TVar (nc 0))
    (worker_model G N MN) SF SV HP).
 - eapply (ArithmeticNormalEnvironmentConstructors.lifted_normal G (syntax_bound N) (normal_bound N)
    (worker_bound N) (entry_bound N) (Add (worker_bound N) (worker_bound N)) (syntax_table N) (normal_table N)
    (entry_table N) (worker_table N) n E F);
   [exact (original_model G N MN)|exact (normal_model G N MN)|exact (entry_model G N MN)|exact (worker_model G N MN)|
    exact (capacities G N MN)| |exact BL|exact NE|exact HS].
   eapply transitive;[apply forget_successor;exact BN|apply ArithmeticAdditionCancellation.extend_right].
Defined.

Definition construct G N n k E
 (MN:derives G (conditions N))
 (CS:derives G (Le (ArithmeticFixedEnvironmentShift.original_capacity n k E) (syntax_bound N)))
 (CW:derives G (Le (ArithmeticFixedEnvironmentShift.worker_capacity n k E) (worker_bound N)))
 (CH:derives G (Le (head_limit n k E) (worker_bound N)))
 (SE:derives G (scoped N n k E))
 (NE:derives G (ArithmeticHereditaryNormalSyntax.environment N n E)) : derives G (result N n k E).
Proof.
 pose proof (ArithmeticFixedEnvironmentShift.construct G N n k E MN CS CW SE) as H.
 pose proof (push 1 (output_bound n k E) G _ MN) as PN;unfold raise in PN;rewrite conditions_rename in PN.
 pose proof (push 1 (output_bound n k E) G _ NE) as PE;unfold raise in PE;rewrite ArithmeticHereditaryNormalSyntax.environment_rename in PE.
 pose proof (push 1 (output_bound n k E) G _ CH) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite head_limit_rename in PC.
 unfold result;change (derives G (exists_block 1 (output_bound n k E)
  (point (rename_parameters S N) (shift_term n) (shift_term k) (shift_term E) (Var 0)))).
 eapply ArithmeticBoundedBlockMapping.map_block;[|exact H].
 eapply (from_shift _ (rename_parameters S N) (shift_term n) (shift_term k) (shift_term E) (Var 0));
 [apply under;exact PN|apply under;exact PE|apply under;exact PC| |
  eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
 unfold shift_term;rewrite <-output_bound_rename;apply under,here.
Defined.
End ArithmeticFixedEnvironmentLift.
Print Assumptions ArithmeticFixedEnvironmentLift.construct.
