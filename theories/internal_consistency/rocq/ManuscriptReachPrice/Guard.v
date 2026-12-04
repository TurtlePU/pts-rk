(** A retained binder is charged to the physical old proof at cutoff [r].
    The active subject has a separate bound because it is an input to raw
    substitution on the next declaration. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticAdditionCancellation
 ArithmeticAdditionOrder ArithmeticPairSquaring ArithmeticSuccessorDeductions ArithmeticProductComparison.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptCompactPrice Require Budget.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptOperandWeakening Require Install Conversion.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G x y := (derives G (Le x y)).

Definition seed mid := it 108 mid.
Definition price mid r := Budget.price (seed mid) r.
Definition subject mid r := Double.ceiling (Add mid r).
Definition carried (w : env) := [w 3;w 4;w 9;w 7;w 8].
Definition state mid r c (w : env) :=
 let b := price mid r in
 And (Le (Add r c) mid) (And (Le (w 5) (subject mid r))
 (And (Le (w 3) b) (And (Le (w 4) b) (And (Le (w 9) b)
 (And (Le (w 7) b) (Le (w 8) b)))))).
Lemma bounded_state mid r c w : bounded (state mid r c w).
Proof. unfold state; repeat first [apply bounded_and | apply bounded_le]. Qed.
Lemma state_sub mid r c w f :
 subst_formula f (state mid r c w) =
 state (subst_term f mid) (subst_term f r) (subst_term f c) (mapped (subst_term f) w).
Proof. unfold state, price, seed, subject, Budget.price, Budget.height, Double.ceiling;
 cbn [subst_formula subst_term]; rewrite ArithmeticTermTowerBounds.iterate_subst; reflexivity. Qed.
Lemma state_ren mid r c w f :
 rename_formula f (state mid r c w) =
 state (rename_term f mid) (rename_term f r) (rename_term f c) (mapped (rename_term f) w).
Proof. unfold state, price, seed, subject, Budget.price, Budget.height, Double.ceiling;
 cbn [rename_formula rename_term]; rewrite ArithmeticTermTowerBounds.iterate_rename; reflexivity. Qed.
Local Ltac part h := first [exact h | exact (and_left _ _ _ h) |
 let rest := constr:(and_right _ _ _ h) in part rest].
Lemma pack G mid r c w (count : le G (Add r c) mid) (active : le G (w 5) (subject mid r))
 (fund : Install.fit G (price mid r) (carried w)) : derives G (state mid r c w).
Proof. unfold state; repeat apply and_intro; first [assumption | apply fund; cbn; tauto]. Qed.
Lemma funds G mid r c w (h : derives G (state mid r c w)) :
 Install.fit G (price mid r) (carried w).
Proof. unfold carried; repeat match goal with
 | |- Install.fit _ _ (_ :: _) => apply Conversion.cons_fit
 | |- Install.fit _ _ [] => exact (Conversion.nil_fit _ _)
 end; part h. Qed.
Lemma count G mid r c w (h : derives G (state mid r c w)) : le G (Add r c) mid.
Proof. exact (and_left _ _ _ h). Qed.
Lemma active G mid r c w (h : derives G (state mid r c w)) : le G (w 5) (subject mid r).
Proof. exact (and_left _ _ _ (and_right _ _ _ h)). Qed.
Lemma visit G mid r c w (h : derives G (state mid r c w)) : le G r mid.
Proof. eapply transitive; [apply ArithmeticAdditionCancellation.extend_right | exact (count _ _ _ _ _ h)]. Qed.
Lemma small G mid r c w (h : derives G (state mid r c w)) : le G (w 5) (it 32 mid).
Proof.
 eapply transitive; [exact (active _ _ _ _ _ h) |].
 eapply transitive; [apply Double.mono; exact (ArithmeticTermTowerBounds.sum_bound G mid r mid
   (reflexive _ _) (visit _ _ _ _ _ h)) |].
 exact (ArithmeticTermTowerBounds.height_monotone 4 32 ltac:(lia) G mid).
Qed.
Lemma spend G mid r c t (budget : le G (Add r c) mid) (child : le G (Succ t) c) :
 le G (Add (Succ r) t) mid.
Proof.
 eapply transitive; [|exact budget].
 eapply left_equality; [apply symmetry, ArithmeticSuccessorDeductions.left_successor |].
 eapply left_equality; [apply arithmetic, addition_successor |].
 apply ArithmeticAdditionOrder.right_monotone; exact child.
Qed.
Lemma shifted G mid r s t (old : le G s (subject mid r)) (shift : le G t (ArithmeticPairSquaring.square s)) :
 le G t (subject mid (Succ r)).
Proof.
 eapply transitive; [exact shift |].
 eapply transitive; [apply ArithmeticPairSquaring.monotone; exact old |].
 eapply right_equality; [apply exponential, exponential, symmetry, arithmetic, addition_successor |].
 eapply right_equality; [apply symmetry, Double.next | apply reflexive].
Qed.
Definition kept := [2;3;4;5;7;8;9].
Theorem same_child G mid c child w t
 (parent : derives G (state mid (w 2) c w)) (smaller : le G child c)
 (same : forall i, In i kept -> derives G (Eq (w i) (t i))) :
 derives G (state mid (t 2) child t).
Proof.
 pose proof (same 2 ltac:(cbn; tauto)) as cutoff.
 assert (pay : derives G (Eq (price mid (w 2)) (price mid (t 2)))).
 { apply exponential, exponential, addition_right, multiplication_right, cutoff. }
 apply pack.
 - eapply transitive; [|exact (count _ _ _ _ _ parent)].
   eapply left_equality; [apply addition_left, cutoff |].
   apply ArithmeticAdditionOrder.right_monotone; exact smaller.
 - eapply right_equality; [apply exponential, exponential, addition_right, cutoff |].
   eapply left_equality; [apply (same 5); cbn; tauto | exact (active _ _ _ _ _ parent)].
 - unfold carried; repeat match goal with
   | |- Install.fit _ _ (_ :: _) => apply Conversion.cons_fit
   | |- Install.fit _ _ [] => exact (Conversion.nil_fit _ _)
   end.
   all: eapply right_equality; [exact pay|].
   all: eapply left_equality; [apply same; cbn; tauto | apply (funds _ _ _ _ _ parent); cbn; tauto].
Qed.
Theorem root G mid c w (old : le G c mid) (s : le G (w 5) (Double.ceiling mid))
 (keys : Install.fit G (seed mid) (carried w)) :
 derives G (state mid Zero c w).
Proof.
 apply pack.
 - eapply left_equality; [apply symmetry, ArithmeticAdditionOrder.left_zero | exact old].
 - eapply right_equality; [apply exponential, exponential, symmetry, arithmetic, addition_zero | exact s].
 - intros t h; eapply transitive; [exact (keys t h) | apply Budget.seed].
Qed.
Print Assumptions same_child.
Print Assumptions shifted.
Print Assumptions root.
