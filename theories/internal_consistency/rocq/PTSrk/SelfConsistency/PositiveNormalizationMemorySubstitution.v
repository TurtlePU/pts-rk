(** Capture-avoiding algebra for the external memory proof device. Keep
    payloads participate in every operation; none is silently discarded. *)
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory.

Module PositiveNormalizationMemorySubstitution.
Import PositiveNormalizationMemory.PositiveNormalizationMemory.

Lemma memory_rename_ext {m n} (f g: Fin m -> Fin n):
  (forall i, f i = g i) ->
  forall t: memory m, memory_rename f t = memory_rename g t.
Proof.
intros. generalize dependent n.
induction t; intros; auto; simpl; f_equal; auto;
apply IHt2; intros; dependent elimination i; auto;
simpl; rewrite H; reflexivity.
Qed.

Lemma memory_replace_ext {m n} (f g: Fin m -> memory n):
  (forall i, f i = g i) ->
  forall t, memory_replace f t = memory_replace g t.
Proof.
assert (memory_transpose_ext: forall m n
  (f g: Fin m -> memory n),
  (forall j, f j = g j) ->
  forall i, memory_transpose f i = memory_transpose g i).
  { clear. intros. dependent elimination i.
    - reflexivity.
    - simpl. rewrite H. reflexivity.
  }
intros. generalize dependent n.
induction t; intros; simpl; f_equal; auto.
Qed.

Create Rewrite HintDb memory_syntax.
Ltac memory_simp :=
  simpl; unfold memory_shift, memory_subst; simpl;
  autorewrite with memory_syntax; auto.

Lemma memory_rename_id {n} (t: memory n):
  memory_rename (fun i => i) t = t.
Proof.
induction t; simpl; f_equal; auto;
transitivity (memory_rename (fun i => i) t2); auto;
apply memory_rename_ext; intros; dependent elimination i; auto.
Qed.
#[local] Hint Rewrite @memory_rename_id: memory_syntax.

Lemma memory_rename_comp {l m n}
  (f: Fin m -> Fin n) (g: Fin l -> Fin m) (t: memory l):
  memory_rename f (memory_rename g t) = memory_rename (fun i => f (g i)) t.
Proof.
generalize dependent n.
generalize dependent m.
induction t; intros; simpl; f_equal; auto;
rewrite IHt2; apply memory_rename_ext;
intros; dependent elimination i; auto.
Qed.
#[local] Hint Rewrite @memory_rename_comp: memory_syntax.

Lemma memory_rename_replace {l m n} (f: Fin m -> Fin n)
  (g: Fin l -> memory m) (t: memory l):
  memory_rename f (memory_replace g t) =
  memory_replace (fun i => memory_rename f (g i)) t.
Proof.
generalize dependent n.
generalize dependent m.
induction t; intros; simpl; f_equal; auto; rewrite IHt2;
apply memory_replace_ext; intros;
dependent elimination i; memory_simp.
Qed.
#[local] Hint Rewrite @memory_rename_replace: memory_syntax.

Lemma memory_replace_rename {l m n} (f: Fin m -> memory n)
  (g: Fin l -> Fin m) (t: memory l):
  memory_replace f (memory_rename g t) = memory_replace (fun i => f (g i)) t.
Proof.
generalize dependent n.
generalize dependent m.
induction t; intros; simpl; f_equal; auto;
rewrite IHt2; apply memory_replace_ext; intros;
dependent elimination i; auto.
Qed.
#[local] Hint Rewrite @memory_replace_rename: memory_syntax.

Lemma memory_replace_var {n} (t: memory n):
  memory_replace (fun x => MVar x) t = t.
Proof.
induction t; simpl; f_equal; auto;
transitivity (memory_replace (fun x => MVar x) t2); auto;
apply memory_replace_ext;
intros; dependent elimination i; auto.
Qed.
#[local] Hint Rewrite @memory_replace_var: memory_syntax.

Lemma memory_replace_replace {l m n} (f: Fin m -> memory n)
  (g: Fin l -> memory m) (t: memory l):
  memory_replace f (memory_replace g t) =
  memory_replace (fun i => memory_replace f (g i)) t.
Proof.
generalize dependent n.
generalize dependent m.
induction t; intros; simpl; f_equal; auto;
rewrite IHt2; apply memory_replace_ext; intros;
dependent elimination i; memory_simp.
Qed.
#[local] Hint Rewrite @memory_replace_replace: memory_syntax.

Lemma memory_rename_subst {n} (t:memory(S n)):
 forall u m(f:Fin n->Fin m),
 memory_rename f(memory_subst t u)=
 memory_subst(memory_rename(weak f)t)(memory_rename f u).
Proof.
 unfold memory_subst;intros;autorewrite with memory_syntax.
 apply memory_replace_ext;intro i;dependent elimination i;reflexivity.
Qed.
#[local] Hint Rewrite @memory_rename_subst : memory_syntax.

Lemma memory_replace_subst {n}(t:memory(S n)):
 forall u m(f:Fin n->memory m),
 memory_replace f(memory_subst t u)=
 memory_subst(memory_replace(memory_transpose f)t)(memory_replace f u).
Proof.
 unfold memory_subst;intros;autorewrite with memory_syntax.
 apply memory_replace_ext;intro i;dependent elimination i;memory_simp.
Qed.

End PositiveNormalizationMemorySubstitution.
Print Assumptions PositiveNormalizationMemorySubstitution.memory_replace_replace.
Print Assumptions PositiveNormalizationMemorySubstitution.memory_rename_subst.
Print Assumptions PositiveNormalizationMemorySubstitution.memory_replace_subst.
