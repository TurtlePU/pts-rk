(** Eliminate bounded child counts through the shared witness telescope. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCheckerProgram
 ArithmeticWorkerWorkProgram ArithmeticWorkerWorkFacts ArithmeticWorkerWorkBounds ArithmeticWorkerWorkSyntax
 ArithmeticWorkerWorkUnary ArithmeticWorkerWorkNodes ArithmeticWorkerWorkWitnesses ArithmeticHereditaryFacts ArithmeticHereditaryProgram ArithmeticCallSyntax.
Module ArithmeticWorkerWorkCompose.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticWorkerWorkProgram.ArithmeticWorkerWorkProgram
 ArithmeticWorkerWorkFacts.ArithmeticWorkerWorkFacts ArithmeticWorkerWorkBounds.ArithmeticWorkerWorkBounds
 ArithmeticWorkerWorkSyntax.ArithmeticWorkerWorkSyntax ArithmeticWorkerWorkUnary.ArithmeticWorkerWorkUnary
 ArithmeticWorkerWorkNodes.ArithmeticWorkerWorkNodes ArithmeticWorkerWorkWitnesses.ArithmeticWorkerWorkWitnesses.
Definition beta G V R T r n A t u v
 (HM:derives G (model (limit V) R (Succ V) T (Succ (limit V))))
 (HB:forall i,i<6->derives G (Le (nth i [r;n;A;t;u;v] Zero) V))
 (HF:derives G (source_fact V R Apply [Succ r;n;binary TLam A t;u;v]))
 (HS:derives G (result V (limit V) T Substitute [r;Zero;n;t;u;v])) :
 derives G (result V (limit V) T Apply [Succ r;n;binary TLam A t;u;v]).
Proof.
 pose (qs:=[Request V (limit V) T Substitute [r;Zero;n;t;u;v]]).
 assert (HA:available_list qs G) by (split;[exact HS|exact tt]).
 pose proof (push qs G _ HM) as PM;unfold raise in PM;rewrite model_rename,!limit_rename in PM.
 pose proof (push qs G _ HF) as PF;unfold raise in PF;rewrite source_fact_rename in PF;cbn [List.map rename_term] in PF;rewrite binary_rename in PF.
 eapply (use G qs _ HA).
 unfold raise;rewrite result_rename,limit_rename;cbn [List.map rename_term];rewrite binary_rename.
 match goal with |-derives ?C _=>pose proof (here _ _ : derives C (certificates qs)) as DD end.
 remember (certificates qs::context qs G) as DG eqn:EG in DD.
 cbn [qs certificates length] in DD;rewrite raise_zero in DD.
 unfold body,value,map_request in DD;cbn [carrier target table operation arguments List.map rename_term] in DD.
 unfold shift_term in DD;rewrite ?limit_rename in DD.
 subst DG.
 eapply (beta_values _ _ _ _ _ _ _ _ _ _ (Var 0));[relax PM| |relax PF| |].
 - intros i Hi;pose proof (push qs G _ (HB i Hi)) as PB;unfold raise in PB;cbn [rename_formula] in PB;
   rewrite <-nth_rename in PB;cbn [List.map rename_term] in PB;relax PB.
 - eapply and_left;eapply and_left;exact DD.
 - eapply and_right;eapply and_left;exact DD.
Defined.

Definition substitution G V R T r m n t u v E
 (HM:derives G (model (limit V) R (Succ V) T (Succ (limit V))))
 (HB:forall i,i<7->derives G (Le (nth i [r;m;n;t;u;v;E] Zero) V))
 (HF:derives G (source_fact V R Substitute [r;m;n;t;u;v]))
 (HE:derives G (ArithmeticHereditaryFacts.fact R (Succ V) ArithmeticHereditaryProgram.Push [m;n;u;E]))
 (HS0:derives G (result V (limit V) T Replace [r;Add m n;E;t;v]))
 : derives G (result V (limit V) T Substitute [r;m;n;t;u;v]).
Proof.
 pose (qs:=[(Request V (limit V) T Replace [r;Add m n;E;t;v])]).
 assert (HA:available_list qs G).
 { split;[exact HS0|].
   exact tt. }
 pose proof (push qs G _ HM) as PM;unfold raise in PM;rewrite model_rename,!limit_rename in PM.
 pose proof (push qs G _ HF) as PF;unfold raise in PF;rewrite source_fact_rename in PF;cbn [List.map rename_term] in PF;rewrite ?binary_rename in PF.
 pose proof (push qs G _ HE) as PE;unfold raise in PE;rewrite ArithmeticHereditaryFacts.fact_rename in PE;cbn [List.map rename_term] in PE.
 eapply (use G qs _ HA).
 unfold raise;rewrite result_rename,limit_rename;cbn [List.map rename_term];rewrite ?binary_rename.
 match goal with |-derives ?C _=>pose proof (here _ _ : derives C (certificates qs)) as DD end.
 remember (certificates qs::context qs G) as DG eqn:EG in DD.
 cbn [qs certificates length] in DD;rewrite !raise_zero in DD.
 unfold body,raise in DD;rewrite ?value_rename in DD.
 unfold value,map_request in DD;cbn [carrier target table operation arguments List.map rename_term] in DD.
 unfold shift_term in DD;rewrite ?rename_term_comp,?limit_rename in DD;cbn [rename_term] in DD;rewrite ?binary_rename,?unary_rename,?numeral_rename in DD.
 subst DG.
 eapply (substitution_values _ (up 1 V) (up 1 R) (up 1 T) (up 1 r) (up 1 m) (up 1 n) (up 1 t) (up 1 u) (up 1 v) (up 1 E) (Var 0));[relax PM| |relax PF|relax PE| | ].
 - intros i Hi;pose proof (push qs G _ (HB i Hi)) as PB;unfold raise in PB;cbn [rename_formula] in PB;rewrite <-nth_rename in PB;cbn [List.map rename_term] in PB;relax PB.
 - eapply and_left;eapply and_left;exact DD.
 - eapply and_right;eapply and_left;exact DD.
Defined.

Definition binder_pi G V R T r n E A B x y D
 (HM:derives G (model (limit V) R (Succ V) T (Succ (limit V))))
 (HB:forall i,i<8->derives G (Le (nth i [r;n;E;A;B;x;y;D] Zero) V))
 (HF:derives G (source_fact V R Replace [r;n;E;binary TPi A B;binary TPi x y]))
 (HE:derives G (ArithmeticHereditaryFacts.fact R (Succ V) ArithmeticHereditaryProgram.EnvShift [E;D]))
 (HS0:derives G (result V (limit V) T Replace [r;n;E;A;x]))
 (HS1:derives G (result V (limit V) T Replace [r;Succ n;binary GExtend D (unary TVar (nc 0));B;y]))
 : derives G (result V (limit V) T Replace [r;n;E;binary TPi A B;binary TPi x y]).
Proof.
 pose (qs:=[(Request V (limit V) T Replace [r;n;E;A;x]);(map_request shift_term (Request V (limit V) T Replace [r;Succ n;binary GExtend D (unary TVar (nc 0));B;y]))]).
 assert (HA:available_list qs G).
 { split;[exact HS0|].
   split;[pose proof (renaming _ _ Datatypes.S HS1) as H;rewrite !result_rename in H;exact H|].
   exact tt. }
 pose proof (push qs G _ HM) as PM;unfold raise in PM;rewrite model_rename,!limit_rename in PM.
 pose proof (push qs G _ HF) as PF;unfold raise in PF;rewrite source_fact_rename in PF;cbn [List.map rename_term] in PF;rewrite ?binary_rename in PF.
 pose proof (push qs G _ HE) as PE;unfold raise in PE;rewrite ArithmeticHereditaryFacts.fact_rename in PE;cbn [List.map rename_term] in PE.
 eapply (use G qs _ HA).
 unfold raise;rewrite result_rename,limit_rename;cbn [List.map rename_term];rewrite ?binary_rename.
 match goal with |-derives ?C _=>pose proof (here _ _ : derives C (certificates qs)) as DD end.
 remember (certificates qs::context qs G) as DG eqn:EG in DD.
 cbn [qs certificates length] in DD;rewrite !raise_zero in DD.
 unfold body,raise in DD;rewrite ?value_rename in DD.
 unfold value,map_request in DD;cbn [carrier target table operation arguments List.map rename_term] in DD.
 unfold shift_term in DD;rewrite ?rename_term_comp,?limit_rename in DD;cbn [rename_term] in DD;rewrite ?binary_rename,?unary_rename,?numeral_rename in DD.
 subst DG.
 eapply (binder_pi_values _ (up 2 V) (up 2 R) (up 2 T) (up 2 r) (up 2 n) (up 2 E) (up 2 A) (up 2 B) (up 2 x) (up 2 y) (up 2 D) (Var 1) (Var 0));[relax PM| |relax PF|relax PE| |  |  | ].
 - intros i Hi;pose proof (push qs G _ (HB i Hi)) as PB;unfold raise in PB;cbn [rename_formula] in PB;rewrite <-nth_rename in PB;cbn [List.map rename_term] in PB;relax PB.
 - eapply and_left;eapply and_left;exact DD.
 - eapply and_right;eapply and_left;exact DD.
 - eapply and_left;eapply and_left;eapply and_right;exact DD.
 - eapply and_right;eapply and_left;eapply and_right;exact DD.
Defined.

Definition binder_lambda G V R T r n E A B x y D
 (HM:derives G (model (limit V) R (Succ V) T (Succ (limit V))))
 (HB:forall i,i<8->derives G (Le (nth i [r;n;E;A;B;x;y;D] Zero) V))
 (HF:derives G (source_fact V R Replace [r;n;E;binary TLam A B;binary TLam x y]))
 (HE:derives G (ArithmeticHereditaryFacts.fact R (Succ V) ArithmeticHereditaryProgram.EnvShift [E;D]))
 (HS0:derives G (result V (limit V) T Replace [r;n;E;A;x]))
 (HS1:derives G (result V (limit V) T Replace [r;Succ n;binary GExtend D (unary TVar (nc 0));B;y]))
 : derives G (result V (limit V) T Replace [r;n;E;binary TLam A B;binary TLam x y]).
Proof.
 pose (qs:=[(Request V (limit V) T Replace [r;n;E;A;x]);(map_request shift_term (Request V (limit V) T Replace [r;Succ n;binary GExtend D (unary TVar (nc 0));B;y]))]).
 assert (HA:available_list qs G).
 { split;[exact HS0|].
   split;[pose proof (renaming _ _ Datatypes.S HS1) as H;rewrite !result_rename in H;exact H|].
   exact tt. }
 pose proof (push qs G _ HM) as PM;unfold raise in PM;rewrite model_rename,!limit_rename in PM.
 pose proof (push qs G _ HF) as PF;unfold raise in PF;rewrite source_fact_rename in PF;cbn [List.map rename_term] in PF;rewrite ?binary_rename in PF.
 pose proof (push qs G _ HE) as PE;unfold raise in PE;rewrite ArithmeticHereditaryFacts.fact_rename in PE;cbn [List.map rename_term] in PE.
 eapply (use G qs _ HA).
 unfold raise;rewrite result_rename,limit_rename;cbn [List.map rename_term];rewrite ?binary_rename.
 match goal with |-derives ?C _=>pose proof (here _ _ : derives C (certificates qs)) as DD end.
 remember (certificates qs::context qs G) as DG eqn:EG in DD.
 cbn [qs certificates length] in DD;rewrite !raise_zero in DD.
 unfold body,raise in DD;rewrite ?value_rename in DD.
 unfold value,map_request in DD;cbn [carrier target table operation arguments List.map rename_term] in DD.
 unfold shift_term in DD;rewrite ?rename_term_comp,?limit_rename in DD;cbn [rename_term] in DD;rewrite ?binary_rename,?unary_rename,?numeral_rename in DD.
 subst DG.
 eapply (binder_lambda_values _ (up 2 V) (up 2 R) (up 2 T) (up 2 r) (up 2 n) (up 2 E) (up 2 A) (up 2 B) (up 2 x) (up 2 y) (up 2 D) (Var 1) (Var 0));[relax PM| |relax PF|relax PE| |  |  | ].
 - intros i Hi;pose proof (push qs G _ (HB i Hi)) as PB;unfold raise in PB;cbn [rename_formula] in PB;rewrite <-nth_rename in PB;cbn [List.map rename_term] in PB;relax PB.
 - eapply and_left;eapply and_left;exact DD.
 - eapply and_right;eapply and_left;exact DD.
 - eapply and_left;eapply and_left;eapply and_right;exact DD.
 - eapply and_right;eapply and_left;eapply and_right;exact DD.
Defined.

Definition application G V R T r n E f u x y v
 (HM:derives G (model (limit V) R (Succ V) T (Succ (limit V))))
 (HB:forall i,i<8->derives G (Le (nth i [r;n;E;f;u;x;y;v] Zero) V))
 (HF:derives G (source_fact V R Replace [r;n;E;binary TApp f u;v]))
 (HS0:derives G (result V (limit V) T Replace [r;n;E;f;x]))
 (HS1:derives G (result V (limit V) T Replace [r;n;E;u;y]))
 (HS2:derives G (result V (limit V) T Apply [r;n;x;y;v]))
 : derives G (result V (limit V) T Replace [r;n;E;binary TApp f u;v]).
Proof.
 pose (qs:=[(Request V (limit V) T Replace [r;n;E;f;x]);(map_request shift_term (Request V (limit V) T Replace [r;n;E;u;y]));(map_request shift_term (map_request shift_term (Request V (limit V) T Apply [r;n;x;y;v])))]).
 assert (HA:available_list qs G).
 { split;[exact HS0|].
   split;[pose proof (renaming _ _ Datatypes.S HS1) as H;rewrite !result_rename in H;exact H|].
   split;[pose proof (renaming _ _ Datatypes.S (renaming _ _ Datatypes.S HS2)) as H;rewrite !result_rename in H;exact H|].
   exact tt. }
 pose proof (push qs G _ HM) as PM;unfold raise in PM;rewrite model_rename,!limit_rename in PM.
 pose proof (push qs G _ HF) as PF;unfold raise in PF;rewrite source_fact_rename in PF;cbn [List.map rename_term] in PF;rewrite ?binary_rename in PF.
 eapply (use G qs _ HA).
 unfold raise;rewrite result_rename,limit_rename;cbn [List.map rename_term];rewrite ?binary_rename.
 match goal with |-derives ?C _=>pose proof (here _ _ : derives C (certificates qs)) as DD end.
 remember (certificates qs::context qs G) as DG eqn:EG in DD.
 cbn [qs certificates length] in DD;rewrite !raise_zero in DD.
 unfold body,raise in DD;rewrite ?value_rename in DD.
 unfold value,map_request in DD;cbn [carrier target table operation arguments List.map rename_term] in DD.
 unfold shift_term in DD;rewrite ?rename_term_comp,?limit_rename in DD;cbn [rename_term] in DD;rewrite ?binary_rename,?unary_rename,?numeral_rename in DD.
 subst DG.
 eapply (application_values _ (up 3 V) (up 3 R) (up 3 T) (up 3 r) (up 3 n) (up 3 E) (up 3 f) (up 3 u) (up 3 x) (up 3 y) (up 3 v) (Var 2) (Var 1) (Var 0));[relax PM| |relax PF| |  |  |  |  | ].
 - intros i Hi;pose proof (push qs G _ (HB i Hi)) as PB;unfold raise in PB;cbn [rename_formula] in PB;rewrite <-nth_rename in PB;cbn [List.map rename_term] in PB;relax PB.
 - eapply and_left;eapply and_left;exact DD.
 - eapply and_right;eapply and_left;exact DD.
 - eapply and_left;eapply and_left;eapply and_right;exact DD.
 - eapply and_right;eapply and_left;eapply and_right;exact DD.
 - eapply and_left;eapply and_left;eapply and_right;eapply and_right;exact DD.
 - eapply and_right;eapply and_left;eapply and_right;eapply and_right;exact DD.
Defined.
End ArithmeticWorkerWorkCompose.
