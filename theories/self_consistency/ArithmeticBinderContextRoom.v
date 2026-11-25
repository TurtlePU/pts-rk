(** Two growing contexts in a descent through paired normalized terms and
    classifiers. A proper source subterm pays for each binder, while the
    three other focused components can decrease weakly. The bound on the
    encoded contexts is independent of their depth. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticTermTowerBounds ArithmeticRawExponentBudget
 ArithmeticFusedSpineLength ArithmeticFusedSpineBudget.
Module ArithmeticBinderContextRoom.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation state:=ArithmeticFusedSpineLength.state.
Local Abbreviation ext:=(ArithmeticCheckerProgram.binary GExtend).
Local Abbreviation limit:=ArithmeticFusedSpineLength.limit.
Definition focus s c u z:=Add (Add s c) (Add u z).
Theorem proper G s c u z s' c' u' z' (S0:derives G (Le (Succ s') s))
 (C:derives G (Le c' c)) (U:derives G (Le u' u)) (Z:derives G (Le z' z)):
 derives G (Le (Succ (focus s' c' u' z'))(focus s c u z)).
Proof.
 unfold focus.
 eapply left_equality;[apply ArithmeticSuccessorDeductions.left_successor|].
 apply ArithmeticAdditionOrder.monotone;[|apply ArithmeticAdditionOrder.monotone;assumption].
 eapply left_equality;[apply ArithmeticSuccessorDeductions.left_successor|].
 apply ArithmeticAdditionOrder.monotone;assumption.
Qed.
Theorem enter G w root j parent child C E a u
 (H:derives G (state w root j parent C E)) (B:derives G (Le (Succ child) parent))
 (A:derives G (Le a parent)) (U:derives G (Le u parent)):
 derives G (state w root (Succ j) child (ext C a)(ext E u)).
Proof.
 pose proof (ArithmeticFusedSpineLength.values _ _ _ _ _ _ _ H) as sizes.
 assert (pay:derives G (Le parent (ArithmeticFusedSpineLength.base w root))).
 { eapply transitive;[eapply and_left;eapply and_right;exact sizes|apply ArithmeticAdditionCancellation.extend_right]. }
 eapply ArithmeticFusedSpineLength.descend;[exact H|exact B|eapply transitive;[exact A|exact pay]|eapply transitive;[exact U|exact pay]].
Qed.
Lemma limit_sub w root f:subst_term f (limit w root)=limit (subst_term f w)(subst_term f root).
Proof. unfold limit;cbn [subst_term];rewrite ArithmeticRawExponentBudget.exponent_subst,ArithmeticFusedSpineBudget.seed_sub;reflexivity. Qed.
Theorem price G w root B (W:derives G (Le w B)) (R:derives G (Le root B)):derives G (Le (limit w root)(it 42 B)).
Proof.
 pose (f:=fun i:nat=>match i with 0=>w|_=>root end).
 pose proof (ArithmeticTermTowerBounds.expression_bound (limit (Var 0)(Var 1)) G f B ltac:(intros [|i];[exact W|exact R])) as H.
 rewrite limit_sub in H;eapply transitive;[exact H|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Theorem root_price G v s c u z (S0:derives G (Le s v)) (C:derives G (Le c v))
 (U:derives G (Le u (it 301 v))) (Z:derives G (Le z (it 301 v))):derives G (Le (focus s c u z)(it 305 v)).
Proof.
 change (derives G (Le (Add (Add s c) (Add u z)) (it 2 (it 2 (it 301 v))))).
 apply (ArithmeticTermTowerBounds.sum_bound G _ _ (it 2 (it 301 v))).
 - apply (ArithmeticTermTowerBounds.sum_bound G _ _ (it 301 v));eapply transitive;[exact S0|apply ArithmeticTermTowerBounds.increasing|exact C|apply ArithmeticTermTowerBounds.increasing].
 - exact (ArithmeticTermTowerBounds.sum_bound _ _ _ _ U Z).
Qed.
Theorem contexts G v s c u z j t C E
 (R:derives G (Le (focus s c u z)(it 305 v))) (H:derives G (state v (focus s c u z) j t C E)):
 derives G (And (Le C (it 347 v))(Le E (it 347 v))).
Proof.
 pose proof (and_right _ _ _ (and_right _ _ _ (ArithmeticFusedSpineLength.values _ _ _ _ _ _ _ H))) as ce.
 assert (B:derives G (Le (limit v (focus s c u z))(it 42 (it 305 v)))) by
 (apply price;[apply ArithmeticTermTowerBounds.increasing|exact R]).
 apply and_intro;eapply transitive;[eapply and_left;exact ce|exact B|eapply and_right;exact ce|exact B].
Qed.
End ArithmeticBinderContextRoom.
Print Assumptions ArithmeticBinderContextRoom.enter.
Print Assumptions ArithmeticBinderContextRoom.contexts.
