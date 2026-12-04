(** Occurrence labels on the active syntax of one selected six-rule
    derivation. Inactive fields retain their complete tagged expressions. *)
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation.

Inductive marked (n : nat) : Type :=
| msort : nat -> marked n
| mpi : nat -> nat -> expr n -> expr (S n) -> marked n
| mvar : Fin n -> marked n
| mlam : nat -> nat -> expr n -> marked (S n) -> marked n
| mapp : marked n -> marked n -> marked n.
Arguments msort {n}.
Arguments mpi {n}.
Arguments mvar {n}.
Arguments mlam {n}.
Arguments mapp {n}.

Fixpoint subject {n} (t : marked n) : expr n :=
  match t with
  | msort i => sort i
  | mpi a b A B => product a b A B
  | mvar i => variable i
  | mlam _ _ A s => abstraction A (subject s)
  | mapp f u => application (subject f) (subject u)
  end.

Fixpoint mren {m n} (f : Fin m -> Fin n) (s : marked m) : marked n :=
  match s with
  | msort i => msort i
  | mpi a b A B => mpi a b (ren f A) (ren (weak f) B)
  | mvar i => mvar (f i)
  | mlam a b A t => mlam a b (ren f A) (mren (weak f) t)
  | mapp h u => mapp (mren f h) (mren f u)
  end.
Definition mlift {m n} (h : Fin m -> marked n) :=
  fin_match (mvar fzero) (fun i => mren fsucc (h i)).
Definition unmark {m n} (h : Fin m -> marked n) i := subject (h i).
Fixpoint msub {m n} (f : Fin m -> marked n) (s : marked m) : marked n :=
  match s with
  | msort i => msort i
  | mpi a b A B => mpi a b (sub (unmark f) A) (sub (lift (unmark f)) B)
  | mvar i => f i
  | mlam a b A t => mlam a b (sub (unmark f) A) (msub (mlift f) t)
  | mapp h u => mapp (msub f h) (msub f u)
  end.
Definition plug {n} (t : marked (S n)) (u : marked n) := msub (fin_match u (@mvar n)) t.

Lemma subject_ren m (s : marked m) : forall n (f : Fin m -> Fin n),
  subject (mren f s) = ren f (subject s).
Proof. induction s; simpl; intros; f_equal; auto. Qed.
Lemma unmark_lift m n (f : Fin m -> marked n) i :
  unmark (mlift f) i = lift (unmark f) i.
Proof. dependent elimination i; [reflexivity|apply subject_ren]. Qed.
Lemma subject_sub m (s : marked m) : forall n (f : Fin m -> marked n),
  subject (msub f s) = sub (unmark f) (subject s).
Proof.
  induction s; intros; simpl; rewrite ?IHs, ?IHs1, ?IHs2; try reflexivity.
  f_equal; apply sub_ext, unmark_lift.
Qed.
Lemma subject_plug n (s : marked (S n)) u : subject (plug s u) = single (subject s) (subject u).
Proof.
  unfold plug, single; rewrite subject_sub; apply sub_ext; intro i;
    dependent elimination i; reflexivity.
Qed.

(** Inverting a labelled lambda recovers its recorded introduction. An
    application stores its shared typing premises here, outside the subject. *)
Fixpoint typed {n} (G : telescope n) (s : marked n) (T : expr n) (g : nat) : Type :=
  match s with
  | mlam a b A t =>
      {B & (g = rank a b) * typed (extend G A a) t B b * conv (product a b A B) T}
  | mapp f u =>
      {a & {A & {B & typed G f (product a g A B) (rank a g) *
                      typed G u A a * conv (single B (subject u)) T}}}
  | _ => judgment G (subject s) T g
  end%type.

Lemma retarget n (G : telescope n) s T U g :
  typed G s T g -> conv T U -> typed G s U g.
Proof.
  destruct s; cbn [typed]; intros J E; try exact (convert J E).
  - destruct J as [B [P F]]; exists B; exact (P, compose F E).
  - destruct J as [a [A [B [P F]]]]; exists a,A,B; exact (P, compose F E).
Defined.

Fixpoint select {n G s T g} (J : @judgment n G s T g) : marked n :=
  match J with
  | ax_var _ i => mvar i
  | ax_sort _ i => msort i
  | ax_product _ a b A B => mpi a b A B
  | intro_abs _ a b A _ _ body => mlam a b A (select body)
  | elim_app _ _ _ _ _ _ _ F U => mapp (select F) (select U)
  | convert J _ => select J
  end.
Lemma selected_subject n G s T g (J : @judgment n G s T g) : subject (select J) = s.
Proof. induction J; simpl; congruence. Qed.
Theorem selected_typing n G s T g (J : @judgment n G s T g) : typed G (select J) T g.
Proof.
  induction J; cbn [select typed subject].
  - apply ax_var.
  - apply ax_sort.
  - apply ax_product.
  - exists B; exact ((eq_refl, IHJ), identical _).
  - exists a,A,B; split; [exact (IHJ1,IHJ2)|rewrite selected_subject; apply identical].
  - eapply retarget; eassumption.
Defined.

Lemma unlabel n (s : marked n) : forall G T g, typed G s T g -> judgment G (subject s) T g.
Proof.
  induction s; intros G T g J; cbn [typed subject] in *; try assumption.
  - destruct J as [B [[-> D] E]]; eapply convert; [apply intro_abs, IHs, D|exact E].
  - destruct J as [a [A [B [[F U] E]]]]; eapply convert;
      [eapply elim_app; [apply IHs1, F|apply IHs2, U]|exact E].
Defined.

Lemma conv_ren m n (f : Fin m -> Fin n) A B : conv A B -> conv (ren f A) (ren f B).
Proof. unfold conv; rewrite !erase_ren; apply renamed. Defined.
Lemma conv_sub m n (f : Fin m -> expr n) A B : conv A B -> conv (sub f A) (sub f B).
Proof. unfold conv; rewrite !erase_sub; apply substituted. Defined.

Lemma marked_renaming m (s : marked m) : forall G T g n (D : telescope n) f,
  renaming G D f -> typed G s T g -> typed D (mren f s) (ren f T) g.
Proof.
  induction s; intros G T g k D h R J; cbn [mren typed subject] in *.
  1-3: exact (rename_judgment _ _ _ _ _ J _ _ _ R).
  - destruct J as [B [[-> body] E]]. exists (ren (weak h) B); split.
    + split; [reflexivity|eapply IHs; [apply lift_renaming, R|exact body]].
    + exact (conv_ren _ _ h _ _ E).
  - destruct J as [a [A [B [[F U] E]]]]. exists a,(ren h A),(ren (weak h) B); split.
    + split; [exact (IHs1 _ _ _ _ _ _ R F)|exact (IHs2 _ _ _ _ _ _ R U)].
    + rewrite subject_ren, <- ren_single; apply conv_ren, E.
Defined.

Definition marked_images {m n} (G : telescope m) (D : telescope n) (h : Fin m -> marked n) :=
  forall i, typed D (h i) (sub (unmark h) (lookup G i)) (grade G i).

Lemma lifted_images m n (G : telescope m) (D : telescope n) h A a :
  marked_images G D h -> marked_images (extend G A a) (extend D (sub (unmark h) A) a) (mlift h).
Proof.
  intros R i; dependent elimination i as [fzero|fsucc i]; cbn [grade lookup fin_match mlift].
  all: rewrite sub_ren; erewrite sub_ext with (g:=fun j => ren fsucc (unmark h j));
      [rewrite <- ren_sub|intro j; apply subject_ren].
  - exact (ax_var (extend D (sub (unmark h) A) a) fzero).
  - eapply marked_renaming; [intro j; split; reflexivity|apply R].
Defined.

Lemma marked_substitution m (s : marked m) : forall G T g n (D : telescope n) h,
  marked_images G D h -> typed G s T g -> typed D (msub h s) (sub (unmark h) T) g.
Proof.
  induction s; intros G T g k D h R J; cbn [msub typed subject] in *.
  1-2: apply (substitute_judgment _ _ _ _ _ J); intro i; apply unlabel, R.
  - destruct (invert _ _ _ _ _ J) as [-> E].
    eapply retarget; [apply R|apply conv_sub, E].
  - destruct J as [B [[-> body] E]]. exists (sub (lift (unmark h)) B); split.
    + split; [reflexivity|rewrite <- (sub_ext _ B _ _ _ (unmark_lift _ _ h));
        apply (IHs _ _ _ _ _ _ (lifted_images _ _ _ _ _ _ _ R) body)].
    + exact (conv_sub _ _ (unmark h) _ _ E).
  - destruct J as [a [A [B [[F U] E]]]]. exists a,(sub (unmark h) A),(sub (lift (unmark h)) B); split.
    + split; [exact (IHs1 _ _ _ _ _ _ R F)|exact (IHs2 _ _ _ _ _ _ R U)].
    + rewrite subject_sub, <- sub_single; apply conv_sub, E.
Defined.

Lemma raw_single_env n (u : marked n) x :
  unmark (fin_match u (@mvar n)) x = fin_match (subject u) variable x.
Proof. dependent elimination x; reflexivity. Qed.

Lemma marked_instantiate n (G : telescope n) A a (s : marked (S n)) B b u :
  typed (extend G A a) s B b -> typed G u A a -> typed G (plug s u) (single B (subject u)) b.
Proof.
  intros J U; unfold plug, single; rewrite <- (sub_ext _ B _ _ _ (raw_single_env _ u)).
  eapply marked_substitution; [|exact J]. intro i; dependent elimination i;
    cbn [lookup grade fin_match]; rewrite sub_ren.
  all: erewrite sub_ext with (g:=@variable _); [rewrite sub_vars|reflexivity].
  - exact U.
  - apply ax_var.
Defined.
