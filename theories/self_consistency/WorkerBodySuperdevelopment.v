(** One bottom-up pass may contract a redex exposed in the function during
    that same pass. Its maximal development is the literal greedy operation. *)
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax AbstractRewriting Reduction Congruence.
From PTSrk.NormalizationComplexity Require Import Greedy.

Module WorkerBodySuperdevelopment.
Inductive sweep n : Term nat n -> Term nat n -> Prop :=
| same t : sweep n t t
| product A A' B B' : sweep n A A' -> sweep (S n) B B' ->
    sweep n (Π A B) (Π A' B')
| abstraction A A' b b' : sweep n A A' -> sweep (S n) b b' ->
    sweep n (lam A b) (lam A' b')
| application f g x y : sweep n f g -> sweep n x y ->
    sweep n (app f x) (app g y)
| contract f A b x y : sweep n f (lam A b) -> sweep n x y ->
    sweep n (app f x) (subst b y).

Lemma renaming m (t u : Term nat m) : sweep m t u -> forall n (r : Fin m -> Fin n),
  sweep n (rename r t) (rename r u).
Proof.
  intro H;induction H;intros;cbn [rename];try solve [constructor;auto].
  autorewrite with syntax. eapply contract;[apply IHsweep1|apply IHsweep2].
Qed.
Lemma transpose_sweep m n (s t : Fin m -> Term nat n) :
  (forall i, sweep n (s i) (t i)) -> forall i, sweep (S n) (transpose s i) (transpose t i).
Proof. intros H i;dependent elimination i;[constructor|apply renaming,H]. Qed.
Lemma replacement m (t : Term nat m) : forall n (s v : Fin m -> Term nat n),
  (forall i, sweep n (s i) (v i)) -> sweep n (replace s t) (replace v t).
Proof.
  induction t;intros;cbn [replace];try solve [constructor;eauto using transpose_sweep|auto].
Qed.
Lemma replace_sweep m (t u : Term nat m) : sweep m t u -> forall n (s v : Fin m -> Term nat n),
  (forall i, sweep n (s i) (v i)) -> sweep n (replace s t) (replace v u).
Proof.
  intro H;induction H;intros;cbn [replace];try solve [apply replacement;assumption|constructor;eauto using transpose_sweep].
  autorewrite with syntax. eapply contract;[apply IHsweep1|apply IHsweep2];assumption.
Qed.
Theorem substitution n (b c : Term nat (S n)) (x y : Term nat n) :
  sweep (S n) b c -> sweep n x y -> sweep n (subst b x) (subst c y).
Proof.
  intros HB HX;unfold subst;apply replace_sweep;[exact HB|].
  intro i;dependent elimination i;[exact HX|constructor].
Qed.

Lemma maximal n (t : Term nat n) : sweep n t (greedy t).
Proof.
  induction t;cbn [greedy];try solve [constructor;auto].
  destruct (greedy t1);try solve [eapply application;eassumption].
  eapply contract;eassumption.
Qed.
Lemma lambda_shape n A b (u : Term nat n) : sweep n (lam A b) u ->
  exists A' b',u=lam A' b' /\ sweep n A A' /\ sweep (S n) b b'.
Proof. intro H;inversion H;subst;repeat eexists;auto using same. Qed.
Theorem triangle n (t u : Term nat n) : sweep n t u -> sweep n u (greedy t).
Proof.
  intro H;induction H;cbn [greedy];try solve [apply maximal|constructor;assumption].
  - destruct (greedy f);try solve [eapply application;eassumption].
    eapply contract;eassumption.
  - destruct (lambda_shape _ _ _ _ IHsweep1) as [C [d [E [_ HB]]]].
    rewrite E;apply substitution;assumption.
Qed.
Corollary monotone n (t u : Term nat n) : sweep n t u -> sweep n (greedy t) (greedy u).
Proof. intro H;apply triangle,triangle,H. Qed.

Lemma step_sweep n (t u : Term nat n) : step nat n t u -> sweep n t u.
Proof. intro H;induction H;try solve [eapply contract;apply same|constructor;auto using same]. Qed.
Lemma sweep_reduces n (t u : Term nat n) : sweep n t u -> reduces_to nat n t u.
Proof.
  intro H;induction H;unfold reduces_to in *;try solve [constructor|
    apply (Π_cong_par nat (fun n => RTC (step nat n)));assumption|
    apply (λ_cong_par nat (fun n => RTC (step nat n)));assumption|
    apply (app_cong_par nat (fun n => RTC (step nat n)));assumption].
  eapply rtc_trans with (y:=app (lam A b) y).
  - apply (app_cong_par nat (fun n => RTC (step nat n)));assumption.
  - apply rtc_in;constructor.
Qed.
Theorem greedy_path n (t u : Term nat n) : reduces_to nat n t u -> reduces_to nat n (greedy t) (greedy u).
Proof.
  intro H;induction H;[constructor|].
  eapply rtc_trans;[apply sweep_reduces,monotone,step_sweep;exact H|exact IHRTC].
Qed.
Theorem rounds_path n r (t u : Term nat n) : reduces_to nat n t u -> reduces_to nat n (rounds r t) (rounds r u).
Proof. revert t u;induction r;intros;[assumption|apply IHr,greedy_path;assumption]. Qed.
Lemma normal_rigid n (t u : Term nat n) : normalb t=true -> reduces_to nat n t u -> t=u.
Proof. intros N H;inversion H;subst;[reflexivity|exfalso;eapply normalb_sound;eassumption]. Qed.
Theorem endpoint n r (t u : Term nat n) : reduces_to nat n t u -> normalb u=true ->
  normalb (rounds r t)=true -> rounds r t=u.
Proof.
  intros H U T. transitivity (rounds r u);[|symmetry;exact (normal_rigid _ u _ U (rounds_sound r u))].
  apply normal_rigid;[exact T|apply rounds_path;exact H].
Qed.
End WorkerBodySuperdevelopment.
Print Assumptions WorkerBodySuperdevelopment.substitution.
Print Assumptions WorkerBodySuperdevelopment.triangle.
Print Assumptions WorkerBodySuperdevelopment.monotone.
Print Assumptions WorkerBodySuperdevelopment.endpoint.
