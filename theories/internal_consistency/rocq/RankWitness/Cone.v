(** Inclusion of strict rank predecessors in the original R language. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require FiniteFold.
From UniformTest Require Order.
From UniformLogic Require Branch.
Import ListNotations FirstOrder FunctionalSyntax.

Local Notation "'sh' t" := (trename fsucc t) (at level 10).

Definition includes {n} (lo hi : term n) :=
  universal (implication (Order.member (variable fzero) (sh lo))
                         (Order.member (variable fzero) (sh hi))).

Lemma apply_at {n} G (lo hi w : term n) :
 derives G (includes lo hi) -> derives G (Order.member w lo) -> derives G (Order.member w hi).
Proof.
 intros all inside. pose proof (universal_elim _ _ _ w all) as at_w.
 unfold instantiate in at_w. cbn [fsubst tsubst fin_match Order.member neg] in at_w.
 rewrite !FiniteFold.instance_shift_term in at_w.
 exact (implication_elim _ _ _ _ at_w inside).
Qed.

Lemma shift_term {n} (x : term n) :
 trename (weak (@fsucc n)) (sh x) = sh (sh x).
Proof. induction x; cbn; congruence. Qed.

Lemma lift {n} (lo hi : term n) : frename fsucc (includes lo hi) = includes (sh lo) (sh hi).
Proof. unfold includes,Order.member,neg. cbn [frename trename weak fin_match].
 now rewrite !shift_term. Qed.

Lemma identity {n} G (t : term n) : derives G (includes t t).
Proof. apply universal_intro,implication_intro,Branch.here. Qed.

Print Assumptions apply_at.
Print Assumptions identity.
