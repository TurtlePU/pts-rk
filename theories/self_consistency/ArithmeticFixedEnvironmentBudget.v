(** A single constant tower allowance for fixed-table environment lifting.
    Only the three raw input fields enter the resource expression. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTermTowerBounds
 ArithmeticFixedEnvironmentShift ArithmeticFixedEnvironmentLift.
Module ArithmeticFixedEnvironmentBudget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition resource n k E:=Add (ArithmeticFixedEnvironmentShift.original_capacity n k E)
 (Add (ArithmeticFixedEnvironmentShift.worker_capacity n k E)
 (Add (ArithmeticFixedEnvironmentLift.head_limit n k E) (ArithmeticFixedEnvironmentLift.output_bound n k E))).
Lemma resource_rename n k E rho : rename_term rho (resource n k E)=resource (rename_term rho n) (rename_term rho k) (rename_term rho E).
Proof. unfold resource;cbn [rename_term];rewrite ArithmeticFixedEnvironmentShift.original_capacity_rename,
 ArithmeticFixedEnvironmentShift.worker_capacity_rename,ArithmeticFixedEnvironmentLift.head_limit_rename,
 ArithmeticFixedEnvironmentLift.output_bound_rename;reflexivity. Qed.
Lemma resource_subst n k E sigma : subst_term sigma (resource n k E)=resource (subst_term sigma n) (subst_term sigma k) (subst_term sigma E).
Proof. unfold resource;cbn [subst_term];rewrite ArithmeticFixedEnvironmentShift.original_capacity_subst,
 ArithmeticFixedEnvironmentShift.worker_capacity_subst,ArithmeticFixedEnvironmentLift.head_limit_subst,
 ArithmeticFixedEnvironmentLift.output_bound_subst;reflexivity. Qed.
Definition original_cover G n k E : derives G (Le (ArithmeticFixedEnvironmentShift.original_capacity n k E) (resource n k E)).
Proof. apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition worker_cover G n k E : derives G (Le (ArithmeticFixedEnvironmentShift.worker_capacity n k E) (resource n k E)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition head_cover G n k E : derives G (Le (ArithmeticFixedEnvironmentLift.head_limit n k E) (resource n k E)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
 eapply transitive;apply ArithmeticDigitBounds.extend_left. Defined.
Definition output_cover G n k E : derives G (Le (ArithmeticFixedEnvironmentLift.output_bound n k E) (resource n k E)).
Proof. eapply transitive;[apply ArithmeticDigitBounds.extend_left|].
 eapply transitive;apply ArithmeticDigitBounds.extend_left. Defined.
Definition worker_syntax G N (MN:derives G (conditions N)) : derives G (Le (worker_bound N) (syntax_bound N)).
Proof. eapply transitive;[exact (ArithmeticCallBounds.call_field G Scope
 [Succ (Add (worker_bound N) (worker_bound N));worker_bound N] 1)|].
 eapply and_left;eapply and_right;exact (capacities G N MN). Defined.
Definition construct G N n k E
 (MN:derives G (conditions N))
 (HC:derives G (Le (resource n k E) (worker_bound N)))
 (SE:derives G (scoped N n k E))
 (NE:derives G (ArithmeticHereditaryNormalSyntax.environment N n E)) :
 derives G (ArithmeticFixedEnvironmentLift.result N n k E).
Proof. apply ArithmeticFixedEnvironmentLift.construct;[exact MN| | | |exact SE|exact NE].
 - eapply transitive;[apply original_cover|eapply transitive;[exact HC|exact (worker_syntax G N MN)]].
 - eapply transitive;[apply worker_cover|exact HC].
 - eapply transitive;[apply head_cover|exact HC].
Defined.
Definition fixed_height:=ArithmeticTermTowerBounds.height (resource (Var 0) (Var 1) (Var 2)).
Definition tower_bound G n k E B (HN:derives G (Le n B)) (HK:derives G (Le k B)) (HE:derives G (Le E B)) :
 derives G (Le (resource n k E) (ArithmeticTermTowerBounds.iterate fixed_height B)).
Proof. pose (sigma:=fun i=>match i with 0=>n|1=>k|_=>E end).
 assert (HB:forall i,derives G (Le (sigma i) B)) by (intros [|[|i]];assumption).
 pose proof (ArithmeticTermTowerBounds.expression_bound (resource (Var 0) (Var 1) (Var 2)) G sigma B HB) as H.
 rewrite resource_subst in H;exact H. Defined.
Definition bounded_construct G N n k E B
 (MN:derives G (conditions N))
 (HN:derives G (Le n B)) (HK:derives G (Le k B)) (HE:derives G (Le E B))
 (HC:derives G (Le (ArithmeticTermTowerBounds.iterate fixed_height B) (worker_bound N)))
 (SE:derives G (scoped N n k E))
 (NE:derives G (ArithmeticHereditaryNormalSyntax.environment N n E)) :
 derives G (ArithmeticFixedEnvironmentLift.result N n k E).
Proof. apply construct;[exact MN| |exact SE|exact NE].
 eapply transitive;[exact (tower_bound G n k E B HN HK HE)|exact HC]. Defined.
Definition universal : derives [] (All (All (All (All (All (All (All (All (All (All (All (All (let N:=HereditaryNormalParameters (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) in Imp (conditions N) (Imp (Le (Var 2) (Var 3)) (Imp (Le (Var 1) (Var 3)) (Imp (Le (Var 0) (Var 3)) (Imp (Le (ArithmeticTermTowerBounds.iterate fixed_height (Var 3)) (worker_bound N)) (Imp (scoped N (Var 2) (Var 1) (Var 0)) (Imp (ArithmeticHereditaryNormalSyntax.environment N (Var 2) (Var 0)) (ArithmeticFixedEnvironmentLift.result N (Var 2) (Var 1) (Var 0))))))))))))))))))))).
Proof. do 12 apply all_intro;do 7 apply imp_intro;eapply bounded_construct;
 [do 6 apply under;apply here|do 5 apply under;apply here|do 4 apply under;apply here|do 3 apply under;apply here|do 2 apply under;apply here|do 1 apply under;apply here|do 0 apply under;apply here]. Defined.
End ArithmeticFixedEnvironmentBudget.
Print Assumptions ArithmeticFixedEnvironmentBudget.construct.
Print Assumptions ArithmeticFixedEnvironmentBudget.tower_bound.
Print Assumptions ArithmeticFixedEnvironmentBudget.bounded_construct.
Print Assumptions ArithmeticFixedEnvironmentBudget.universal.
