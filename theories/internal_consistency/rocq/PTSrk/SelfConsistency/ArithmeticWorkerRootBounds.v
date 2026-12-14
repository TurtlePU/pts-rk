(** Uniform polynomial guards for the source side of a binder. Actual
    source child fields remain bounded by the original source worker C. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder
 ArithmeticFormulaActions ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram
 ArithmeticHereditaryFacts ArithmeticPairSquaring ArithmeticFixedPolynomialEnvironmentShift
 ArithmeticPolynomialEnvironmentBounds ArithmeticPolynomialEnvironmentPreservation ArithmeticLiftedEnvironmentSyntax.
Module ArithmeticWorkerRootBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticFixedPolynomialEnvironmentShift.ArithmeticFixedPolynomialEnvironmentShift ArithmeticLiftedEnvironmentSyntax.ArithmeticLiftedEnvironmentSyntax.
Definition source_original C:=original_capacity C C C.
Definition source_worker C:=worker_capacity C C C.
Definition variable_head C:=invoke Scope [Succ C;unary TVar (nc 0)].
Definition scope_head C:=query EnvScope [Succ C;Succ C;C].
Lemma source_original_rename C f : rename_term f (source_original C)=source_original (rename_term f C).
Proof. apply original_capacity_rename. Qed.
Lemma source_worker_rename C f : rename_term f (source_worker C)=source_worker (rename_term f C).
Proof. apply worker_capacity_rename. Qed.
Lemma variable_head_rename C f : rename_term f (variable_head C)=variable_head (rename_term f C).
Proof. unfold variable_head;rewrite invoke_rename;reflexivity. Qed.
Lemma scope_head_rename C f : rename_term f (scope_head C)=scope_head (rename_term f C).
Proof. unfold scope_head,query;rewrite invoke_rename;reflexivity. Qed.
Definition seed_bound G C n k E (HN:derives G (Le n C)) (HK:derives G (Le k C)) (HE:derives G (Le E C)) :
 derives G (Le (seed n k E) (seed C C C)).
Proof. apply pair_monotone;[apply reflexive|apply pair_monotone;[exact HN|apply pair_monotone;[exact HK|apply pair_monotone;[exact HE|apply reflexive]]]]. Defined.
Definition original_bound G C n k E (HN:derives G (Le n C)) (HK:derives G (Le k C)) (HE:derives G (Le E C)) :
 derives G (Le (original_capacity n k E) (source_original C)).
Proof. apply ArithmeticPolynomialEnvironmentBounds.numeric_monotone,ArithmeticPolynomialEnvironmentBounds.query_monotone;apply seed_bound;assumption. Defined.
Definition worker_bound G C n k E (HN:derives G (Le n C)) (HK:derives G (Le k C)) (HE:derives G (Le E C)) :
 derives G (Le (worker_capacity n k E) (source_worker C)).
Proof.
 pose proof (seed_bound G C n k E HN HK HE) as HS.
 apply ArithmeticAdditionOrder.monotone.
 - apply pair_monotone;[apply reflexive|apply pair_monotone;[exact HS|apply pair_monotone;[apply ArithmeticPairSquaring.monotone;exact HS|apply reflexive]]].
 - apply pair_monotone;[apply reflexive|apply pair_monotone;[apply successor_monotone;exact HS|]].
   apply pair_monotone;[exact HS|apply pair_monotone;[apply ArithmeticPairSquaring.monotone;exact HS|apply reflexive]].
Defined.
Definition source_lift G C B R W T n k E X
 (MR:derives G (model B R (Succ B)))
 (MW:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (CS:derives G (Le (source_original C) B)) (CW:derives G (Le (source_worker C) W))
 (CZ:derives G (Le (invoke Natural [Zero;Zero]) B))
 (CV:derives G (Le (variable_head C) B)) (CH:derives G (Le (scope_head C) W))
 (HN:derives G (Le n C)) (HK:derives G (Le k C)) (HE:derives G (Le E C))
 (BX:derives G (Le (lifted X) C))
 (SE:derives G (ArithmeticHereditaryFacts.fact T (Succ W) EnvScope [n;k;E]))
 (HX:derives G (ArithmeticHereditaryFacts.fact T (Succ W) EnvShift [E;X])) :
 derives G (ArithmeticHereditaryFacts.fact T (Succ W) EnvScope [Succ n;Succ k;lifted X]).
Proof.
 eapply ArithmeticPolynomialEnvironmentPreservation.lifted_scope;[exact MR|exact MW|exact CZ| | |].
 - eapply transitive;[|exact CV];apply pair_monotone;[apply reflexive|apply pair_monotone;[apply successor_monotone;exact HN|apply reflexive]].
 - eapply transitive;[|exact CH];apply pair_monotone;[apply reflexive|apply pair_monotone;[apply successor_monotone;exact HN|]].
   apply pair_monotone;[apply successor_monotone;exact HK|apply pair_monotone;[exact BX|apply reflexive]].
 - eapply ArithmeticPolynomialEnvironmentPreservation.shifted_scope;[exact MR|exact MW| | |exact SE|exact HX].
   + eapply transitive;[exact (original_bound G C n k E HN HK HE)|exact CS].
   + eapply transitive;[exact (worker_bound G C n k E HN HK HE)|exact CW].
Defined.
End ArithmeticWorkerRootBounds.
Print Assumptions ArithmeticWorkerRootBounds.source_lift.
