(** Transfer guarded constructor typing to the actual bounded output pair.
    Existing worker functionality identifies both witnesses; the bounded
    existential is mapped without changing its witnesses or allowance. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedBlockMapping ArithmeticClauseAssignments ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedReplacementSyntax ArithmeticSupportedLiftResult ArithmeticLiftedEnvironmentSyntax
 ArithmeticFusedBinderAssembly ArithmeticFusedBinderOutputs ArithmeticHereditaryFunctionLeaves
 ArithmeticFusedFutureWorldEnvironment ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureGuardedLeaves
 ArithmeticFusedFutureGuardedResult.
Module ArithmeticFusedFutureGuardedOutputs.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation wall:=ArithmeticFusedFutureGuardedWorld.all.
Local Abbreviation point P N:=(ArithmeticTypedReplacementSyntax.point P N (worker_bound N) (worker_table N)).
Definition product G P N Q r k C n D E A b Y Z H0 g u V
 (model:derives G (conditions N)) (domain:derives G (replaced N r n E A Y))
 (shift:derives G (ArithmeticSupportedLiftResult.shifted N E H0))
 (body:derives G (replaced N r (Succ n) (ArithmeticLiftedEnvironmentSyntax.lifted H0) b Z))
 (out:derives G (point P N r k C n D E (binary TPi A b) (unary TSort g) u V))
 (guarded:derives G (wall Q n D (binary TPi Y Z) (unary TSort g))):derives G (wall Q n D u V).
Proof.
 eapply ArithmeticFusedFutureGuardedLeaves.values;[| |exact guarded].
 - exact (ArithmeticFusedBinderOutputs.binder _ N false r n E A b Y Z H0 u
    model domain shift body (and_left _ _ _ out)).
 - exact (ArithmeticHereditaryFunctionLeaves.sort_value _ (ArithmeticFusedBinderAssembly.worker N) r n E g V
    (ArithmeticFusedBinderAssembly.functional _ _ model) (and_left _ _ _ (and_right _ _ _ out))).
Defined.
Definition abstraction G P N Q r k C n D E A b t Y Z U H0 u V
 (model:derives G (conditions N)) (domain:derives G (replaced N r n E A Y))
 (shift:derives G (ArithmeticSupportedLiftResult.shifted N E H0))
 (codomain:derives G (replaced N r (Succ n) (ArithmeticLiftedEnvironmentSyntax.lifted H0) b Z))
 (body:derives G (replaced N r (Succ n) (ArithmeticLiftedEnvironmentSyntax.lifted H0) t U))
 (out:derives G (point P N r k C n D E (binary TLam A t) (binary TPi A b) u V))
 (guarded:derives G (wall Q n D (binary TLam Y U) (binary TPi Y Z))):derives G (wall Q n D u V).
Proof.
 eapply ArithmeticFusedFutureGuardedLeaves.values;[| |exact guarded].
 - exact (ArithmeticFusedBinderOutputs.binder _ N true r n E A t Y U H0 u
    model domain shift body (and_left _ _ _ out)).
 - exact (ArithmeticFusedBinderOutputs.binder _ N false r n E A b Y Z H0 V
    model domain shift codomain (and_left _ _ _ (and_right _ _ _ out))).
Defined.
Definition output P t A u V:=ArithmeticTypedReplacementSyntax.point
 (ArithmeticFusedFutureWorldEnvironment.source P) (ArithmeticFusedFutureWorldEnvironment.target P)
 (worker_bound (ArithmeticFusedFutureWorldEnvironment.target P)) (worker_table (ArithmeticFusedFutureWorldEnvironment.target P))
 (Succ Zero) (ArithmeticFusedFutureWorldEnvironment.arity P) (ArithmeticFusedFutureWorldEnvironment.domain P)
 (ArithmeticFusedFutureWorldEnvironment.depth P) (ArithmeticFusedFutureWorldEnvironment.context P)
 (ArithmeticFusedFutureWorldEnvironment.env P) t A u V.
Definition computed P B t A:=ArithmeticTypedReplacementSyntax.result
 (ArithmeticFusedFutureWorldEnvironment.source P) (ArithmeticFusedFutureWorldEnvironment.target P) B
 (worker_bound (ArithmeticFusedFutureWorldEnvironment.target P)) (worker_table (ArithmeticFusedFutureWorldEnvironment.target P))
 (Succ Zero) (ArithmeticFusedFutureWorldEnvironment.arity P) (ArithmeticFusedFutureWorldEnvironment.domain P)
 (ArithmeticFusedFutureWorldEnvironment.depth P) (ArithmeticFusedFutureWorldEnvironment.context P)
 (ArithmeticFusedFutureWorldEnvironment.env P) t A.
Definition lift_computed G P Q B t A (h:derives G (computed P B t A))
 (step:forall J f,(forall X,derives G X->derives J (rename_formula f X))->forall u V,
  derives J (output (ArithmeticFusedFutureWorldEnvironment.ren f P) (rename_term f t) (rename_term f A) u V)->
  derives J (ArithmeticFusedFutureGuardedResult.point (ArithmeticFusedFutureWorldEnvironment.ren f P)
   (ArithmeticFusedFutureGuardedWorld.ren f Q) (rename_term f t) (rename_term f A) u V)):
 derives G (ArithmeticFusedFutureGuardedResult.result P Q B t A).
Proof.
 unfold ArithmeticFusedFutureGuardedResult.result.
 change (derives G (exists_block 2 B (output (ArithmeticFusedFutureWorldEnvironment.lift 2 P)
  (up 2 t) (up 2 A) (Var 1) (Var 0)))) in h.
 eapply (ArithmeticBoundedBlockMapping.map_block 2 B);[|exact h].
 eapply (step _ (fun i=>2+i));[intros X hx;apply under;exact (push 2 B G _ hx)|apply here].
Defined.
Definition open_result G P Q B t A X (h:derives G (ArithmeticFusedFutureGuardedResult.result P Q B t A))
 (step:forall J f,(forall Z,derives G Z->derives J (rename_formula f Z))->forall u V,
  derives J (Le u (rename_term f B))->derives J (Le V (rename_term f B))->
  derives J (ArithmeticFusedFutureGuardedResult.point (ArithmeticFusedFutureWorldEnvironment.ren f P)
   (ArithmeticFusedFutureGuardedWorld.ren f Q) (rename_term f t) (rename_term f A) u V)->
  derives J (rename_formula f X)):derives G X.
Proof.
 unfold ArithmeticFusedFutureGuardedResult.result in h.
 eapply (eliminate 2 B);[|exact h];unfold raise.
 eapply (step _ (fun i=>2+i) ltac:(intros Z hz;apply under;exact (push 2 B G _ hz)) (Var 1) (Var 0)).
 - apply under;apply ArithmeticClauseAssignments.variable_bound;lia.
 - apply under;apply ArithmeticClauseAssignments.variable_bound;lia.
 - apply here.
Defined.
End ArithmeticFusedFutureGuardedOutputs.
Print Assumptions ArithmeticFusedFutureGuardedOutputs.product.
Print Assumptions ArithmeticFusedFutureGuardedOutputs.abstraction.
Print Assumptions ArithmeticFusedFutureGuardedOutputs.lift_computed.
Print Assumptions ArithmeticFusedFutureGuardedOutputs.open_result.
