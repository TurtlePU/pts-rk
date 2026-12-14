(** Earlier typed lambda origins for the actual computed variable outputs.
    The retained row is opened once and identified with both worker outputs. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticArgumentPruning
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedShiftLambda
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticRetainedLambdaOrigin ArithmeticRetainedNormalOrigin ArithmeticRetainedOriginObserver
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedLeaves
 ArithmeticFusedFutureComputedEntry ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureObserverChoice.
Module ArithmeticFusedFutureVariableOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation joined s v:=(ArithmeticFusedFutureComputedEntry.joined (local s v)).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Definition result s v u V:=ArithmeticRetainedLambdaOrigin.result (target s) (target_depth v)
 (original_target s) (passed v) u V.
Lemma result_ren s v u V f:rename_formula f (result s v u V)=result (move_setup f s) (move_frame f v)
 (rename_term f u) (rename_term f V).
Proof. unfold result;rewrite ArithmeticRetainedLambdaOrigin.result_ren,target_ren;reflexivity. Qed.
Definition variable_at G s v a i A u V x X (h:derives G (start s v))
 (num:derives G (fact (syntax_table (classifier s)) (Succ (syntax_bound (classifier s))) Natural [a;i]))
 (bi:derives G (Le (Succ i) (arity v))) (lk:derives G (lookup (classifier s) (domain v) i A))
 (row:derives G (ArithmeticFusedFutureGuardedFrame.point s v i A x X))
 (out:derives G (joined s v (unary TVar a) A u V)) (head:derives G (lambda u)):
 derives G (result s v u V).
Proof.
 pose proof (ArithmeticFusedFutureGuardedLeaves.variable_values G s v a i A u V x X h num bi lk row out) as same.
 assert (hx:derives G (lambda x)) by
  (eapply ArithmeticTypedShiftLambda.shape_equal;[apply symmetry;exact (and_left _ _ _ same)|exact head]).
 assert (hp:derives G (ArithmeticTypingOffsetSetup.conditions (target s))) by
  (field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ h))))).
 eapply ArithmeticRetainedLambdaOrigin.values;[exact (and_left _ _ _ same)|exact (and_right _ _ _ same)|].
 eapply (ArithmeticRetainedLambdaOrigin.recover _ _ (storage v) _ _ _ (depth v) (context v));
 [exact hp|field (and_left _ _ _ row)|exact hx].
Defined.
Definition variable G s v a i A u V (h:derives G (start s v)) (st:derives G (stored_for true s v))
 (num:derives G (fact (syntax_table (classifier s)) (Succ (syntax_bound (classifier s))) Natural [a;i]))
 (bi:derives G (Le (Succ i) (arity v))) (lk:derives G (lookup (classifier s) (domain v) i A))
 (out:derives G (joined s v (unary TVar a) A u V)) (head:derives G (lambda u)):
 derives G (result s v u V).
Proof.
 pose proof (push 2 (storage v) G _ h) as hh;unfold raise in hh;rewrite start_ren in hh.
 pose proof (push 2 (storage v) G _ num) as nn;unfold raise in nn;rewrite fact_rename in nn.
 pose proof (push 2 (storage v) G _ bi) as bb.
 pose proof (push 2 (storage v) G _ lk) as ll;unfold raise in ll;rewrite lookup_rename,class_ren in ll.
 pose proof (push 2 (storage v) G _ out) as oo;unfold raise in oo;
 rewrite ArithmeticFusedFutureComputedEntry.joined_ren,local_ren,ArithmeticArgumentPruning.unary_rename in oo.
 pose proof (push 2 (storage v) G _ head) as hd;unfold raise in hd;rewrite lambda_rename in hd.
 eapply (eliminate 2 (storage v));[|exact (ArithmeticFusedFutureGuardedFrame.construct _ _ _ _ _ h st bi lk)].
 unfold raise;rewrite result_ren.
 eapply (variable_at _ (move_setup (fun j=>2+j) s) (move_frame (fun j=>2+j) v)
  (up 2 a) (up 2 i) (up 2 A) (up 2 u) (up 2 V) (Var 1) (Var 0));
 [apply under;exact hh|rewrite <-class_ren;apply under;exact nn|apply under;exact bb|apply under;exact ll|apply here|apply under;exact oo|].
 apply under;exact hd.
Defined.
Definition normal_variable G s v a i A u V (h:derives G (start s v)) (st:derives G (stored_for true s v))
 (num:derives G (fact (syntax_table (classifier s)) (Succ (syntax_bound (classifier s))) Natural [a;i]))
 (bi:derives G (Le (Succ i) (arity v))) (lk:derives G (lookup (classifier s) (domain v) i A))
 (out:derives G (joined s v (unary TVar a) A u V)) (head:derives G (lambda u)):
 derives G (ArithmeticRetainedNormalOrigin.certificate (target s) (target_depth v) (original_target s) (passed v) u V).
Proof.
 eapply (ArithmeticRetainedNormalOrigin.construct _ _ (interpretation s) _ _ _ _ _ (depth v));
 [field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ h))))|
  field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ h))))|
  exact (variable G s v a i A u V h st num bi lk out head)|field (and_left _ _ _ out)].
Defined.
Definition observed_variable G s v a i A u V (h:derives G (start s v)) (st:derives G (stored_for true s v))
 (num:derives G (fact (syntax_table (classifier s)) (Succ (syntax_bound (classifier s))) Natural [a;i]))
 (bi:derives G (Le (Succ i) (arity v))) (lk:derives G (lookup (classifier s) (domain v) i A))
 (out:derives G (joined s v (unary TVar a) A u V)) (head:derives G (lambda u)):
 derives G (ArithmeticRetainedOriginObserver.certificate (target s) (target_depth v) (original_target s) (passed v) u V).
Proof.
 eapply ArithmeticRetainedOriginObserver.promote;
 [field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ h))))|
 exact (normal_variable G s v a i A u V h st num bi lk out head)].
Defined.
End ArithmeticFusedFutureVariableOrigin.
Print Assumptions ArithmeticFusedFutureVariableOrigin.variable_at.
Print Assumptions ArithmeticFusedFutureVariableOrigin.variable.
Print Assumptions ArithmeticFusedFutureVariableOrigin.normal_variable.
Print Assumptions ArithmeticFusedFutureVariableOrigin.observed_variable.
