(** Realization in PTSrk itself. Work at the output carrier X and
    assemble an open body of type X. The last three abstractions are
    part of the output numeral, so the equation uses beta alone. *)
From Stdlib Require Import PeanoNat Lia.
From PTSrk Require Import Ranks.
From PTSrk.Cumulative Require Export ExactRank Branches.
Local Existing Instance RankSorts.

Fixpoint expression {k n} (p : polynomial k) (args : Fin k -> Term nat n)
    (A s z : Term nat n) : Term nat n :=
  match p with
  | number c => times c s z
  | sum a b => expression a args A s (expression b args A s z)
  | factor v a => expression a args A (args v $ A $ s) z
  end.

Fixpoint compile {k n} (t : tree k) (args : Fin k -> Term nat n)
    (A s z : Term nat n) : Term nat n :=
  match t with
  | leaf p => expression p args A s z
  | branch v yes no =>
      args v $ A $ lam A (shift (compile yes args A s z)) $ compile no args A s z
  end.

(** Lower-rank arguments cannot affect a visible result. Supply the
    literal zero at the output rank in each of their places. *)
Definition slot {k} (i : Fin k -> nat) j (v : Fin k) : Term nat k :=
  if Nat.eqb (i v) j then var v else literal j 0.
Definition carrier {k} : Term nat (S (S (S k))) := var (fsucc (fsucc fzero)).
Definition arguments {k} (i : Fin k -> nat) j (v : Fin k) :=
  shift (shift (shift (slot i j v))).
Definition body {k} (i : Fin k -> nat) j (t : tree k) : Term nat k :=
  lam (𝓤 j) (lam (endo (var fzero)) (lam (var (fsucc fzero))
    (compile t (arguments i j) carrier (var (fsucc fzero)) (var fzero)))).
Definition program {k} (i : Fin k -> nat) j (t : tree k) :=
  abstract_inputs i (body i j t).

Section Typing.
Context {k n : nat} (G : Ctx nat n) (args : Fin k -> Term nat n)
  (A : Term nat n) (j : nat).
Hypotheses (ha : old G A (𝓤 j))
  (typed : forall v, old G (args v) (numeral_type j)).

Lemma action v : old G (args v $ A) (endo (endo A)).
Proof.
  pose proof (@typ_app nat RankSorts n G _ (church_family (var fzero))
    _ (𝓤 j) (typed v) ha) as h.
  unfold church_family, endo, arrow, shift, subst in h |- *. cbn in h |- *.
  rewrite !rename_comp in h |- *. exact h.
Qed.

Lemma expression_typed p s z : old G s (endo A) -> old G z A ->
  old G (expression p args A s z) A.
Proof.
  revert s z. induction p; cbn [expression]; intros s z hs hz.
  - apply (@times_typed RankSorts); assumption.
  - apply IHp1; [assumption | apply IHp2; assumption].
  - apply IHp; [apply arrow_app with (A:=endo A); [apply action | assumption] | assumption].
Qed.

Lemma compile_typed t s z : old G s (endo A) -> old G z A ->
  old G (compile t args A s z) A.
Proof.
  intros hs hz. induction t; cbn [compile].
  - apply expression_typed; assumption.
  - apply arrow_app with (A:=A); [|assumption].
    apply arrow_app with (A:=endo A); [apply action |].
    eapply typ_λ with (ℓ:=j); [assumption |apply weakening; assumption].
Qed.
End Typing.

Theorem program_typed {k} (i : Fin k -> nat) j (t : tree k) :
  old ε (program i j t) (signature i j).
Proof.
  apply abstract_typed. unfold closed. rewrite numeral_subst.
  unfold body. eapply typ_λ with (ℓ:=0); [apply typ_𝓤; reflexivity |].
  eapply typ_λ with (ℓ:=S j); [apply endo_rank; old_var |].
  eapply typ_λ with (ℓ:=j); [old_var |].
  eapply compile_typed with (j:=j); [unfold carrier; old_var | | old_var | old_var].
  intro v. unfold arguments.
  assert (a : old (declarations i) (slot i j v) (numeral_type j)).
  { unfold slot. destruct (Nat.eqb (i v) j) eqn:e; [|apply literal_typed].
    apply Nat.eqb_eq in e. rewrite <- e, <- (declaration i v). apply typ_var. }
  pose proof (@weakening nat _ _ RankSorts _ _ (𝓤 j) a) as b.
  pose proof (@weakening nat _ _ RankSorts _ _ (endo (var fzero)) b) as c.
  exact (@weakening nat _ _ RankSorts _ _ (var (fsucc fzero)) c).
Qed.

Lemma expression_replace {k n l} (r : Fin n -> Term nat l) (p : polynomial k) xs A s z :
  replace r (expression p xs A s z) =
  expression p (fun v => replace r (xs v)) (replace r A) (replace r s) (replace r z).
Proof.
  revert s z. induction p; cbn [expression replace]; intros.
  - apply replace_times.
  - rewrite IHp1, IHp2. reflexivity.
  - apply IHp.
Qed.

Lemma compile_replace {k n l} (r : Fin n -> Term nat l) (t : tree k) xs A s z :
  replace r (compile t xs A s z) =
  compile t (fun v => replace r (xs v)) (replace r A) (replace r s) (replace r z).
Proof.
  induction t; cbn [compile replace].
  - apply expression_replace.
  - rewrite <- IHt1, <- IHt2. unfold shift.
    rewrite replace_rename, rename_replace. reflexivity.
Qed.

Section Evaluation.
Context {k : nat} (args : Fin k -> obj) (j : nat) (m : Fin k -> nat).
Hypothesis supplied : forall v, args v = literal j (m v).

Lemma expression_runs p (s z : obj) :
  expression p args X s z =ᵝ times (evaluate p m) s z.
Proof.
  revert s z. induction p as [c | a ha b hb | v a ha]; cbn [expression evaluate]; intros.
  - reflexivity.
  - eapply chain; [apply ha |]. rewrite <- sum_count.
    clear ha. generalize (evaluate a m). intro q.
    induction q; [apply hb | cbn; cong_simple; exact IHq].
  - rewrite supplied. eapply chain; [apply ha | apply scale_count].
Qed.

Lemma compile_runs t : compile t args X next seed =ᵝ count (run t m).
Proof.
  induction t as [p | v yes hy no hn]; cbn [compile run].
  - apply expression_runs.
  - rewrite supplied. eapply chain.
    + apply def_equiv_prop. eexists. split; [apply literal_iterates | constructor].
    + destruct (m v); [exact hn |]. cbn [times positive Nat.eqb negb].
      eapply chain; [apply eq_in, step_beta |]. rewrite shift_plug. exact hy.
Qed.
End Evaluation.

Lemma read_argument {k} (i m : Fin k -> nat) j v :
  replace (transpose (transpose (transpose (@inputs k 0 i m)))) (arguments i j v) =
    literal j (visible i j m v).
Proof.
  unfold arguments, shift. rewrite !replace_rename.
  change (replace (fun x => shift (shift (shift (@inputs k 0 i m x)))) (slot i j v)
          = literal j (visible i j m v)).
  unfold slot, visible, clock. destruct (Nat.eqb (i v) j) eqn:e.
  - cbn [replace]. unfold inputs. apply Nat.eqb_eq in e. rewrite e, !shift_literal. reflexivity.
  - apply literal_subst.
Qed.

Theorem program_runs {k} (i : Fin k -> nat) j t m :
  supply (program i j t) (inputs i m) =ᵝ literal j (run t (visible i j m)).
Proof.
  unfold program. eapply chain; [apply abstract_runs |].
  unfold body. cbn [replace]. rewrite compile_replace.
  unfold literal at 1. do 3 apply λ_cong_r.
  apply (compile_runs _ j _ (read_argument i m j)).
Qed.

Theorem realize {k} (i : Fin k -> nat) j h :
  by_pattern i j h -> Arity.represents RankSorts i j h.
Proof.
  intro parts. destruct (select i j h parts) as [t ok].
  exists (program i j t). split; [apply program_typed |].
  intro m. rewrite ok. apply program_runs.
Qed.

Print Assumptions program_typed.
Print Assumptions program_runs.
Print Assumptions realize.
