(** The application-free grammar is an actual finite least relation in EA.
    Its bits classify sorts, variables and arbitrarily nested products or
    abstractions. One table works for every source in the observer. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticPairDeductions StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions
 ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticCheckerProgram ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant
 ArithmeticHornInstanceSyntax ArithmeticGroundHornSyntax ArithmeticBoundedHornOperator ArithmeticHornOperatorActions ArithmeticHornClosureLaws
 ArithmeticPositiveActions ArithmeticHornPruning ArithmeticHornCases ArithmeticFiniteLeastRelation ArithmeticPositiveClosureSyntax ArithmeticGroundClauseConstruction
 ArithmeticClauseArguments ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseAssignments
 ArithmeticCallBounds ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticBinaryConstructors ArithmeticStructuralCallBounds ArithmeticBinderSkeletonSyntax.
Module ArithmeticBinderSkeletonGrammar.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHornProofs.ArithmeticHornProofs
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticBoundedHornOperator.ArithmeticBoundedHornOperator
 ArithmeticHornCases.ArithmeticHornCases ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Definition leaf tag:ArithmeticHornProofs.clause:={|head:=unary tag (Var 0);premises:=[];guards:=[]|}.
Definition binder tag:ArithmeticHornProofs.clause:={|head:=binary tag (Var 0) (Var 1);premises:=[Var 0;Var 1];guards:=[]|}.
Definition rules:=[leaf TSort;leaf TVar;binder TPi;binder TLam].
Definition width W:=binary TApp W W.
Definition model W X:=ArithmeticPositiveClosureSyntax.least (operator rules (shift_term (width W))) X (Succ (width W)).
Definition models G W:derives G (BEx (capacity (Succ (width W))) (model (shift_term W) (Var 0))).
Proof.
 pose proof (ArithmeticFiniteLeastRelation.construct_least G (operator rules (shift_term (width W))) (Succ (width W)) (operator_bounded _ _)) as H.
 unfold ArithmeticPositiveActions.insert in H;rewrite ArithmeticHornOperatorActions.operator_rename in H;exact H.
Defined.
Lemma model_rename W X f:rename_formula f (model W X)=model (rename_term f W) (rename_term f X).
Proof. unfold model,width;rewrite ArithmeticPositiveClosureSyntax.least_rename,ArithmeticHornOperatorActions.operator_rename,!binary_rename;reflexivity. Qed.
Definition room G q W a b (A:derives G (Le a W)) (B:derives G (Le b W)):derives G (Le (binary (tag q) a b) (width W)).
Proof. apply ArithmeticStructuralCallBounds.pair_monotone;[destruct q;apply numeral_order;cbn;lia|apply ArithmeticStructuralCallBounds.pair_monotone;assumption]. Defined.
Definition outcome q X a b:=match q with PiNode|LamNode=>ArithmeticBinderSkeletonSyntax.children X a b|AppNode=>Bot end.
Definition classify G W X q a b (M:derives G (model W X)) (A:derives G (Le a W)) (B:derives G (Le b W))
 (K:derives G (member X (binary (tag q) a b))):derives G (outcome q X a b).
Proof.
 eapply (ArithmeticHornCases.run rules G (width W) X (Succ (width W)) (binary (tag q) a b));[|eapply ArithmeticHornPruning.member_instance;[exact M|apply successor_monotone;exact (room G q W a b A B)|exact K]].
 Local Ltac head_eq q a b k cl x := match goal with |-derives (?F::?C) _ =>
   assert (x:derives (F::C) (Eq (head cl) (up k (binary (tag q) a b)))) by (eapply and_left;apply here);
   unfold up in x;rewrite binary_rename in x end.
 Local Ltac fail_tag E:=apply false_elim;eapply unary_distinct;[|exact E];discriminate.
 split;[unfold branch;head_eq q a b 1 (leaf TSort) E;destruct q;fail_tag E|].
 split;[unfold branch;head_eq q a b 1 (leaf TVar) E;destruct q;fail_tag E|].
 Local Ltac both_parts W X k cl E :=
 unfold raise,outcome,ArithmeticBinderSkeletonSyntax.children;cbn [rename_formula];rewrite !member_rename;
 match goal with |-derives (?F::?C) _ =>
 let V:=fresh in assert (V:derives (F::C) (values (predicate (up k X) (up k (Succ (width W)))) (premises cl))) by (do 2 eapply and_right;apply here);
 apply and_intro;
 [eapply ArithmeticBinderSkeletonSyntax.member_eq;[eapply binary_first;exact E|let U:=fresh in pose proof (ArithmeticClauseArguments.value_nth (premises cl) _ _ 0 ltac:(cbn;lia) V) as U;rewrite predicate_inst in U;eapply and_right;exact U]
 |eapply ArithmeticBinderSkeletonSyntax.member_eq;[eapply binary_second;exact E|let U:=fresh in pose proof (ArithmeticClauseArguments.value_nth (premises cl) _ _ 1 ltac:(cbn;lia) V) as U;rewrite predicate_inst in U;eapply and_right;exact U]] end.
 split;[unfold branch;head_eq q a b 2 (binder TPi) E;destruct q;[both_parts W X 2 (binder TPi) E|fail_tag E|fail_tag E]|].
 split;[unfold branch;head_eq q a b 2 (binder TLam) E;destruct q;[fail_tag E|both_parts W X 2 (binder TLam) E|fail_tag E]|exact tt].
Defined.
Theorem closed G W X (M:derives G (model W X)):derives G (ArithmeticBinderSkeletonSyntax.closed W X).
Proof.
 pose proof (push 2 W G _ M) as P;unfold raise in P;rewrite model_rename in P.
 apply ArithmeticBoundedQuantifierBlocks.introduce;unfold ArithmeticBinderSkeletonSyntax.tests.
 Local Ltac one G W P q := apply imp_intro;eapply (classify _ _ _ q (Var 1) (Var 0));[apply under;exact P|apply under;apply (ArithmeticClauseAssignments.variable_bound 2 W G);lia|apply under;apply (ArithmeticClauseAssignments.variable_bound 2 W G);lia|apply here].
 apply and_intro;[one G W P PiNode|apply and_intro;[one G W P LamNode|one G W P AppNode]].
Qed.
Definition install G W X c j env t (lookup:nth_error rules j=Some c) (M:derives G (model W X)) (H:derives G (Le t (width W)))
 (V:forall i,i<local_count c->derives G (Le (env i) (width W)))
 (E:derives G (Eq (subst_term (ArithmeticLocalAssignments.assign (local_count c) env) (head c)) t))
 (C:derives G (subst_formula (ArithmeticLocalAssignments.assign (local_count c) env) (ArithmeticClauseInvariant.tests c)))
 (K:derives G (values (predicate X (Succ (width W))) (map (subst_term (ArithmeticLocalAssignments.assign (local_count c) env)) (premises c)))):
 derives G (member X t).
Proof.
 pose proof (ArithmeticGroundClauseConstruction.program_instance _ rules c j (width W) X (Succ (width W)) env t lookup V E C K) as F.
 unfold program_at in F;rewrite ArithmeticHornClosureLaws.instance_formula in F.
 eapply imp_elim;[eapply ArithmeticPositiveClosureSyntax.use_closed;[apply ArithmeticFiniteLeastRelation.least_closed;exact M|apply successor_monotone;exact H]|exact F].
Defined.
Definition leaf_tag (var:bool):=if var then TVar else TSort.
Definition binder_tag (lam:bool):=if lam then TLam else TPi.
Definition leaf_member G W X var a (M:derives G (model W X)) (H:derives G (Le (unary (leaf_tag var) a) (width W))):
 derives G (member X (unary (leaf_tag var) a)).
Proof.
 eapply (install G W X (leaf (leaf_tag var)) (if var then 1 else 0) (fun _=>a));
 [destruct var;reflexivity|exact M|exact H| |destruct var;apply eq_reflexivity|destruct var;apply eq_reflexivity|destruct var;apply eq_reflexivity].
 intros j J;eapply transitive;[|exact H];apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound.
Defined.
Definition binder_member G W X lam a b (M:derives G (model W X)) (A:derives G (member X a)) (B:derives G (member X b))
 (H:derives G (Le (binary (binder_tag lam) a b) (width W))):derives G (member X (binary (binder_tag lam) a b)).
Proof.
 assert (La:derives G (Le a (width W))) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,first_bound|exact H]).
 assert (Lb:derives G (Le b (width W))) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,second_bound|exact H]).
 eapply (install G W X (binder (binder_tag lam)) (if lam then 3 else 2) (fun i=>match i with 0=>a|_=>b end));
 [destruct lam;reflexivity|exact M|exact H|intros [|j] J;assumption|destruct lam;apply eq_reflexivity|destruct lam;apply eq_reflexivity|].
 destruct lam;change (derives G (And (inst a (predicate X (Succ (width W)))) (And (inst b (predicate X (Succ (width W)))) (Eq Zero Zero))));
 rewrite !predicate_inst;repeat apply and_intro;first [assumption|apply successor_monotone;assumption|apply eq_reflexivity].
Defined.
End ArithmeticBinderSkeletonGrammar.
Print Assumptions ArithmeticBinderSkeletonGrammar.models.
Print Assumptions ArithmeticBinderSkeletonGrammar.closed.
Print Assumptions ArithmeticBinderSkeletonGrammar.binder_member.
