(** A strict outer source row reserves a full remembered row pool.  Its
    arithmetic index still counts individual source rows.  Interpreting
    that index at the selected physical scale gives each such row a
    separate interval of absolute binder grades. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticHereditaryNormalSetup ArithmeticTypedFamilyInvariant ArithmeticFusedGradedFamily
 ArithmeticFusedMemoryFamily ArithmeticFusedMemorySource ArithmeticFusedStagedSource
 ArithmeticFusedMemoryHorizon ArithmeticTypingRowDescent ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticDigitBounds ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticMultiplicationLaws ArithmeticMultiplicationOrder ArithmeticFusedSourceRange.
Module ArithmeticFusedPrepaidBudgetScale.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Module I:=ArithmeticTypedFamilyInvariant.ArithmeticTypedFamilyInvariant.
Module D:=ArithmeticFusedStagedSource.ArithmeticFusedStagedSource.
Module M:=ArithmeticFusedMemoryFamily.ArithmeticFusedMemoryFamily.
Module S:=ArithmeticFusedMemorySource.ArithmeticFusedMemorySource.
Local Abbreviation N:=ArithmeticTypingRowDescent.carrier.
Definition stride O:=Succ (N O).
Definition absolute O g:=Mul (stride O) g.
Definition physical P:=let r:=M.graded P in
 M.Family (ArithmeticFusedGradedFamily.Family (M.frame P) (ArithmeticFusedGradedFamily.seed r)
 (absolute (M.observer P) (ArithmeticFusedGradedFamily.grade r))) (M.observer P).
Lemma physical_ren P f:M.ren f (physical P)=physical (M.ren f P).
Proof. reflexivity. Qed.
Lemma physical_sub P f:M.sub f (physical P)=physical (M.sub f P).
Proof. reflexivity. Qed.
Definition schema:I.signature.
Proof.
 refine {| I.schema_family:=M.family; I.schema_action:=M.action;
  I.schema_ext:=M.action_ext; I.schema_comp:=M.action_comp; I.schema_id:=M.action_id;
  I.schema_origin:=M.origin; I.schema_spec:=fun P=>M.spec (physical P) |}.
 - reflexivity.
 - intros;apply M.spec_bounded.
 - intros;rewrite M.spec_ren,physical_ren;reflexivity.
 - intros;rewrite M.spec_sub,physical_sub;reflexivity.
Defined.
Definition observation:D.observation.
Proof.
 refine {| D.payload:=S.retained; D.move:=S.action;
  D.move_ext:=D.move_ext S.observation; D.move_comp:=D.move_comp S.observation;
  D.move_id:=D.move_id S.observation; D.result_schema:=schema;
  D.at_grade:=D.at_grade S.observation |};reflexivity.
Defined.
Definition rows:=D.rows observation.
Definition child:=D.child_within observation.
Definition original_typing:=D.original_typing observation.

Definition initial G O:derives G (Eq (absolute O Zero) Zero).
Proof. apply arithmetic,multiplication_zero. Defined.
Definition strict G O g:derives G (Eq (absolute O (Succ g)) (Add (absolute O g) (stride O))).
Proof. apply arithmetic,multiplication_successor. Defined.
Definition funded G Main O e g (bound:derives G (Le g (N Main))):
 derives G (Le (absolute O g) (ArithmeticFusedMemoryHorizon.horizon Main O e)).
Proof.
 eapply transitive;[apply ArithmeticMultiplicationOrder.right_monotone;exact bound|].
 eapply transitive;apply ArithmeticDigitBounds.extend_left.
Defined.
End ArithmeticFusedPrepaidBudgetScale.
Print Assumptions ArithmeticFusedPrepaidBudgetScale.child.
Print Assumptions ArithmeticFusedPrepaidBudgetScale.original_typing.
Print Assumptions ArithmeticFusedPrepaidBudgetScale.funded.
