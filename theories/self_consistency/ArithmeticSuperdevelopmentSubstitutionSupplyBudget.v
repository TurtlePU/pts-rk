(** Four fixed intervals suffice for the whole simultaneous square, uniformly
    in the length and choices of both input edges. The witness checkers for
    node count and sort support can be chosen above any supplied scope model. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticExponentLaws ArithmeticSuperdevelopmentSubstitutionHeight ArithmeticSuperdevelopmentSubstitutionScope ArithmeticSuperdevelopmentSubstitutionShiftCapacity ArithmeticSuperdevelopmentSubstitutionShiftModels ArithmeticSuperdevelopmentSubstitutionActionModels ArithmeticSuperdevelopmentSubstitutionArgumentAction ArithmeticWorkerBodyRankOneResult ArithmeticScopeCarrier ArithmeticScopePolynomialRecovery ArithmeticTypedSourceSuperReplayHeight ArithmeticParallelPassBounds ArithmeticCallSyntax ArithmeticWorkerBodyParallelProgram ArithmeticTermNodesBounds ArithmeticTermNodesProgram ArithmeticWorkerBodySortShift ArithmeticWorkerBodySortSupport.
Module ArithmeticSuperdevelopmentSubstitutionSupplyBudget.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation code:=ArithmeticWorkerBodyRankOneResult.code.
Local Abbreviation capacity:=ArithmeticScopePolynomialRecovery.capacity.
Local Abbreviation scope:=ArithmeticScopeCarrier.scope_limit.
Local Abbreviation fuel w:=(Add w (code w)).
Definition tier:=iterate 400.
Definition compact w:=tier w.
Definition scopes w:=tier (compact w).
Definition raw w:=tier (scopes w).
Definition room w:=tier (raw w).
Lemma room_height w: room w=iterate 1600 w.
Proof. unfold room,raw,scopes,compact,tier;rewrite <-!iterate_add;reflexivity. Qed.
Lemma room_rename w f:rename_term f (room w)=room (rename_term f w).
Proof. rewrite !room_height,iterate_rename;reflexivity. Qed.
Definition larger G w:derives G (Le w (tier w)):=increasing 400 G w.
Definition raise G w k (N:k<=400):derives G (Le (iterate k w) (tier w)):=height_monotone k 400 N G w.
Definition advance G w k j t (P:derives G (Le t (iterate k w))) (N:j+k<=400):derives G (Le (iterate j t) (tier w)).
Proof. eapply transitive;[apply monotone;exact P|rewrite <-iterate_add;exact (raise G w (j+k) N)]. Defined.
Local Opaque iterate.
Definition fuel_price G w:derives G (Le (fuel w) (iterate 26 w)).
Proof. rewrite (iterate_add 2 24);apply sum_bound;[apply increasing|apply ArithmeticTypedSourceSuperReplayHeight.output]. Defined.
Definition replay G k w (H:k<=299):derives G (Le (iterate k (fuel w)) (compact w)).
Proof. eapply advance;[apply fuel_price|lia]. Defined.
Definition replay_input G w:derives G (Le (ArithmeticParallelPassBounds.runs w) (compact w)).
Proof. eapply transitive;[apply ArithmeticTypedSourceSuperReplayHeight.graph|apply raise;lia]. Defined.
Definition raw_input G w:derives G (Le (ArithmeticParallelPassBounds.raw w) (compact w)).
Proof. eapply transitive;[apply ArithmeticTypedSourceSuperReplayHeight.syntax|apply raise;lia]. Defined.
Definition recover G t:derives G (Le (capacity (scope t)) (iterate 110 t)).
Proof. rewrite (iterate_add 56 54);eapply transitive;[|apply monotone,ArithmeticSuperdevelopmentSubstitutionHeight.scope].
 pose proof (expression_bound (capacity (Var 0)) G (fun _=>scope t) _ (fun _=>reflexive _ _)) as H;rewrite ArithmeticScopePolynomialRecovery.capacity_subst in H;exact H. Defined.
Definition scope_room G t:derives G (Le (ArithmeticSuperdevelopmentSubstitutionScope.limit t t) (tier t)).
Proof.
 unfold ArithmeticSuperdevelopmentSubstitutionScope.limit,ArithmeticSuperdevelopmentSubstitutionScope.auxiliary.
 eapply transitive;[apply ArithmeticSuperdevelopmentSubstitutionHeight.scope|].
 eapply (advance G t 113 54);[|lia];rewrite (iterate_add 2 111);apply sum_bound;[apply increasing|].
 rewrite (iterate_add 110 1);eapply transitive;[apply recover|apply monotone,ArithmeticExponentLaws.lower].
Defined.
Definition small_scopes G w:derives G (Le (capacity (scope (Add (Succ (Succ (compact w))) (fuel w)))) (scopes w)).
Proof. eapply transitive;[apply recover|]. eapply (advance G (compact w) 4 110);[|lia];rewrite (iterate_add 2 2);apply sum_bound.
 - rewrite (iterate_add 1 1);eapply transitive;[apply ArithmeticExponentLaws.lower|apply (monotone 1),ArithmeticExponentLaws.lower].
 - eapply transitive;[eapply transitive;[apply fuel_price|apply raise;lia]|apply increasing].
Defined.
Definition weakening_scopes G w:derives G (Le (capacity (scope (fuel w))) (scopes w)).
Proof. eapply transitive;[apply recover|]. eapply transitive;[apply monotone;eapply transitive;[apply fuel_price|apply raise;lia]|apply raise;lia]. Defined.
Definition shifted_raw G t:derives G (Le (ArithmeticSuperdevelopmentSubstitutionShiftCapacity.limit t) (tier t)).
Proof.
 unfold ArithmeticSuperdevelopmentSubstitutionShiftCapacity.limit,ArithmeticSuperdevelopmentSubstitutionShiftCapacity.middle.
 assert (M:derives G (Le (scope (Succ (Succ t))) (iterate 56 t))).
 { rewrite (iterate_add 54 2);eapply transitive;[apply ArithmeticSuperdevelopmentSubstitutionHeight.scope|apply monotone];change (derives G (Le (Succ (Succ t)) (iterate 1 (iterate 1 t))));eapply transitive;[apply ArithmeticExponentLaws.lower|apply (monotone 1),ArithmeticExponentLaws.lower]. }
 eapply transitive;[apply sum_bound with (B:=iterate 150 t);[eapply transitive;[exact M|apply height_monotone;lia]|rewrite (iterate_add 94 56);eapply transitive;[apply ArithmeticSuperdevelopmentSubstitutionHeight.raw|apply monotone;exact M]]|rewrite <-iterate_add;apply raise;lia].
Defined.
Definition positive_scope G t:derives G (Le (scope (Succ t)) (tier t)).
Proof. eapply transitive;[apply ArithmeticSuperdevelopmentSubstitutionHeight.scope|eapply (advance G t 1);[apply ArithmeticExponentLaws.lower|lia]]. Defined.
Definition room_query G t:derives G (Le (ArithmeticSuperdevelopmentSubstitutionShiftModels.ceiling t) (tier t)).
Proof.
 pose proof (expression_bound (ArithmeticWorkerBodyParallelProgram.query (Succ (Var 0)) (Var 0) (Var 0)) G (fun _=>t) t (fun _=>reflexive G t)) as H;unfold ArithmeticWorkerBodyParallelProgram.query in H;rewrite ArithmeticCallSyntax.invoke_subst in H.
 eapply transitive;[exact H|apply raise;vm_compute;lia].
Defined.
Definition plain_query G t:derives G (Le (ArithmeticSuperdevelopmentSubstitutionActionModels.ceiling t) (tier t)).
Proof.
 pose proof (expression_bound (ArithmeticWorkerBodyParallelProgram.query (Var 0) (Var 0) (Var 0)) G (fun _=>t) t (fun _=>reflexive G t)) as H;unfold ArithmeticWorkerBodyParallelProgram.query in H;rewrite ArithmeticCallSyntax.invoke_subst in H.
 eapply transitive;[exact H|apply raise;vm_compute;lia].
Defined.
End ArithmeticSuperdevelopmentSubstitutionSupplyBudget.
Print Assumptions ArithmeticSuperdevelopmentSubstitutionSupplyBudget.scope_room.
Print Assumptions ArithmeticSuperdevelopmentSubstitutionSupplyBudget.shifted_raw.
