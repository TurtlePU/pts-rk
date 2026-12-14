(** Native six-rule derivations of the revision, §10. Conversion consumes
    a beta equation of the tagged erasures and preserves the declared grade.
    No well-formedness derivation is required for a context or a product. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import AbstractRewriting Congruence Reduction DefEq.
From ManuscriptWeakHead Require Import TaggedSyntax.

Definition rank a b := Nat.max (S a) b.

Inductive telescope : nat -> Type :=
| empty : telescope 0
| extend {n} : telescope n -> expr n -> nat -> telescope (S n).

Fixpoint lookup {n} (G : telescope n) : Fin n -> expr n :=
  match G with
  | empty => fun i => match i with end
  | extend D A _ => fun i => ren fsucc (fin_match A (lookup D) i)
  end.
Fixpoint grade {n} (G : telescope n) : Fin n -> nat :=
  match G with
  | empty => fun i => match i with end
  | extend D _ a => fin_match a (grade D)
  end.

Inductive judgment : forall {n}, telescope n -> expr n -> expr n -> nat -> Type :=
| ax_var {n} (G : telescope n) i : judgment G (variable i) (lookup G i) (grade G i)
| ax_sort {n} (G : telescope n) i : judgment G (sort i) (sort 0) 0
| ax_product {n} (G : telescope n) a b A B :
    judgment G (product a b A B) (sort (rank a b)) 0
| intro_abs {n} (G : telescope n) a b A s B :
    judgment (extend G A a) s B b ->
    judgment G (abstraction A s) (product a b A B) (rank a b)
| elim_app {n} (G : telescope n) a b A B f u :
    judgment G f (product a b A B) (rank a b) -> judgment G u A a ->
    judgment G (application f u) (single B u) b
| convert {n} (G : telescope n) t A B a :
    judgment G t A a -> conv A B -> judgment G t B a.
Arguments convert {n G t A B a} _ _.

Definition renaming {m n} (G : telescope m) (D : telescope n) (f : Fin m -> Fin n) :=
  forall i, lookup D (f i) = ren f (lookup G i) /\ grade D (f i) = grade G i.

Lemma lift_renaming m n (G : telescope m) (D : telescope n) f A a :
  renaming G D f -> renaming (extend G A a) (extend D (ren f A) a) (weak f).
Proof.
  intros H i; dependent elimination i as [fzero|fsucc i]; simpl.
  - split; [now rewrite !ren_ren|reflexivity].
  - destruct (H i) as [E K]; rewrite E, K; split; [now rewrite !ren_ren|reflexivity].
Qed.

Lemma rename_judgment m (G : telescope m) t T a (H : judgment G t T a) :
  forall n (D : telescope n) f, renaming G D f -> judgment D (ren f t) (ren f T) a.
Proof.
  induction H; intros k D h R; simpl.
  - destruct (R i) as [E K]; rewrite <- E, <- K; apply ax_var.
  - apply ax_sort.
  - apply ax_product.
  - apply intro_abs, IHjudgment, lift_renaming, R.
  - rewrite ren_single; eapply elim_app; [apply IHjudgment1|apply IHjudgment2]; exact R.
  - eapply convert; [apply IHjudgment; exact R|].
    unfold conv in *; rewrite !erase_ren; apply renamed; assumption.
Defined.

Lemma weaken n (G : telescope n) t T b A a :
  judgment G t T b -> judgment (extend G A a) (ren fsucc t) (ren fsucc T) b.
Proof. intro H; eapply rename_judgment; [exact H|intro i; split; reflexivity]. Defined.

Definition substitution {m n} (G : telescope m) (D : telescope n) (f : Fin m -> expr n) :=
  forall i, judgment D (f i) (sub f (lookup G i)) (grade G i).

Lemma lift_substitution m n (G : telescope m) (D : telescope n) f A a :
  substitution G D f -> substitution (extend G A a) (extend D (sub f A) a) (lift f).
Proof.
  intros H i; dependent elimination i as [fzero|fsucc i]; simpl; rewrite sub_ren.
  - change (judgment (extend D (sub f A) a) (variable fzero) (sub (fun i => ren fsucc (f i)) A) a).
    rewrite <- ren_sub; exact (ax_var (extend D (sub f A) a) fzero).
  - change (judgment (extend D (sub f A) a) (ren fsucc (f i))
               (sub (fun j => ren fsucc (f j)) (lookup G i)) (grade G i)).
    rewrite <- ren_sub; apply weaken, H.
Defined.

Theorem substitute_judgment m (G : telescope m) t T a (H : judgment G t T a) :
  forall n (D : telescope n) f, substitution G D f -> judgment D (sub f t) (sub f T) a.
Proof.
  induction H; intros k D h R; simpl.
  - apply R.
  - apply ax_sort.
  - apply ax_product.
  - apply intro_abs, IHjudgment, lift_substitution, R.
  - rewrite sub_single; eapply elim_app; [apply IHjudgment1|apply IHjudgment2]; exact R.
  - eapply convert; [apply IHjudgment; exact R|].
    unfold conv in *; rewrite !erase_sub; apply substituted; assumption.
Defined.

(** Same-grade lexical context conversion replays the source tree. A
    changed declaration contributes its supplied equation at variable uses. *)
Theorem change_context n (G D : telescope n) t T g :
  (forall i, grade D i = grade G i) ->
  (forall i, conv (lookup D i) (lookup G i)) ->
  judgment G t T g -> judgment D t T g.
Proof.
  intros grades equations J.
  assert (R : substitution G D variable).
  { intro i; rewrite sub_vars, <- grades.
    exact (convert (ax_var D i) (equations i)). }
  pose proof (substitute_judgment _ _ _ _ _ J _ _ _ R) as K.
  rewrite !sub_vars in K; exact K.
Defined.

Lemma instantiate n (G : telescope n) A a s B b u :
  judgment (extend G A a) s B b -> judgment G u A a ->
  judgment G (single s u) (single B u) b.
Proof.
  intros H U; apply (substitute_judgment _ _ _ _ _ H); intro i.
  dependent elimination i; simpl; rewrite sub_ren, sub_vars; [exact U|apply ax_var].
Defined.

(** Inversion strips every final conversion, composing its supplied equation.
    The result keeps the actual introduction labels and premises. *)
Definition principal {n} (G : telescope n) (t T : expr n) (g : nat) : Type :=
  match t with
  | variable i => (g = grade G i) * conv (lookup G i) T
  | sort _ => (g = 0) * conv (sort 0) T
  | product a b _ _ => (g = 0) * conv (sort (rank a b)) T
  | abstraction A s =>
      {a & {b & {B & (g = rank a b) * judgment (extend G A a) s B b *
                       conv (product a b A B) T}}}
  | application f u =>
      {a & {A & {B & judgment G f (product a g A B) (rank a g) *
                     judgment G u A a * conv (single B u) T}}}
  end%type.

Lemma principal_convert n (G : telescope n) t A B a :
  principal G t A a -> conv A B -> principal G t B a.
Proof.
  destruct t; cbn [principal]; intros P E.
  - destruct P as [g0 Q]; exact (g0, compose Q E).
  - destruct P as [g0 Q]; exact (g0, compose Q E).
  - destruct P as [gi Q]; exact (gi, compose Q E).
  - destruct P as [a' [b [T [[K D] Q]]]].
    exists a', b, T; exact ((K, D), compose Q E).
  - destruct P as [a' [T [U [[F V] Q]]]].
    exists a', T, U; exact ((F, V), compose Q E).
Defined.

Lemma invert n (G : telescope n) t T g (H : judgment G t T g) : principal G t T g.
Proof.
  induction H; cbn [principal].
  - split; [reflexivity|apply identical].
  - split; [reflexivity|apply identical].
  - split; [reflexivity|apply identical].
  - exists a,b,B; split; [split; [reflexivity|assumption]|apply identical].
  - exists a,A,B; split; [split; assumption|apply identical].
  - exact (principal_convert _ _ _ _ _ _ IHjudgment c).
Defined.

(** Preservation returns a derivation in Type, so the active position is
    supplied as computational data. *)
Inductive position_step {n} : expr n -> expr n -> Type :=
| at_beta A s u : position_step (application (abstraction A s) u) (single s u)
| at_body A s t : @position_step (S n) s t -> position_step (abstraction A s) (abstraction A t)
| at_function f g u : position_step f g -> position_step (application f u) (application g u)
| at_argument f u v : position_step u v -> position_step (application f u) (application f v).

Lemma erased_step n (t u : expr n) : position_step t u -> conv t u.
Proof.
  intro H; induction H; unfold conv in *; cbn [erase].
  - rewrite erase_single; apply contract.
  - unfold abs; apply lambda_body; exact IHposition_step.
  - apply operator; exact IHposition_step.
  - apply operand; exact IHposition_step.
Defined.

Theorem preserve n (t u : expr n) (step : position_step t u) :
  forall G T g, judgment G t T g -> judgment G u T g.
Proof.
  induction step; intros G T k D.
  - destruct (invert _ _ _ _ _ D) as [a [A' [B [[F U] E]]]].
    destruct (invert _ _ _ _ _ F) as [c [d [C [[_ body] products]]]].
    destruct (product_fields _ _ _ _ _ _ _ _ _ products) as [[[<- <-] dom] cod].
    eapply convert; [eapply instantiate; [exact body|eapply convert; [exact U|exact (reverse dom)]]|].
    unfold conv in *; eapply compose; [|exact E]; rewrite !erase_single.
    apply substituted; exact cod.
  - destruct (invert _ _ _ _ _ D) as [a [b [B [[-> body] E]]]].
    eapply convert; [apply intro_abs, IHstep, body|exact E].
  - destruct (invert _ _ _ _ _ D) as [a [A [B [[F U] E]]]].
    eapply convert; [eapply elim_app; [apply IHstep, F|exact U]|exact E].
  - destruct (invert _ _ _ _ _ D) as [a [A [B [[F U] E]]]].
    eapply convert; [eapply elim_app; [exact F|apply IHstep, U]|].
    unfold conv in *; eapply compose; [|exact E]; rewrite !erase_single.
    apply family_equation; exact (reverse (erased_step _ _ _ step)).
Defined.

Definition is_abs {n} (t : expr n) :=
  match t with abstraction _ _ => true | _ => false end.

Fixpoint head_step {n} (t : expr n) : option (expr n) :=
  match t with
  | application f u =>
      match f with
      | abstraction _ s => Some (single s u)
      | _ => option_map (fun g => application g u) (head_step f)
      end
  | _ => None
  end.

Lemma stuck_children n (f u : expr n) :
  head_step (application f u) = None -> head_step f = None /\ is_abs f = false.
Proof.
  destruct f; simpl; try discriminate; auto.
  change (option_map (fun g => application g u) (head_step (application f1 f2)) = None ->
          head_step (application f1 f2) = None /\ false = false).
  destruct (head_step (application f1 f2)); simpl; intuition discriminate.
Qed.

Definition sort_context {n} (G : telescope n) :=
  forall i, grade G i = 0 /\ exists r, lookup G i = sort r.

Lemma stuck_nonlambda n (t : expr n) : forall G T g,
  sort_context G -> head_step t = None -> is_abs t = false ->
  judgment G t T g -> g = 0 /\ exists r, inhabited (conv (sort r) T).
Proof.
  induction t; intros G T g C stop neutral D;
    pose proof (invert _ _ _ _ _ D) as P; cbn [principal] in P.
  - destruct P; split; eauto using inhabits.
  - destruct P; split; eauto using inhabits.
  - destruct P as [E H], (C f) as [K [r L]]; rewrite L in H; split; eauto using eq_trans, inhabits.
  - discriminate.
  - destruct (stuck_children _ _ _ stop) as [S N], P as [a [A [B [[F U] E]]]].
    destruct (IHt1 _ _ _ C S N F) as [K _]; unfold rank in K; lia.
Qed.

Definition probe_context := extend empty (sort 0) 0.
Definition X : expr 1 := variable fzero.

Lemma probe_sorts : sort_context probe_context.
Proof. intros i; dependent elimination i as [fzero|fsucc i]; [split; [reflexivity|now exists 0]|inversion i]. Qed.

Theorem terminal n (G : telescope n) (t : expr n) i :
  sort_context G -> head_step t = None -> judgment G t (variable i) 0 -> False.
Proof.
  intros C stop D. destruct (is_abs t) eqn:L.
  - destruct t; try discriminate.
    destruct (invert _ _ _ _ _ D) as [a [b [B [[E _] _]]]]; unfold rank in E; lia.
  - destruct (stuck_nonlambda _ _ _ _ _ C stop L D) as [_ [r [E]]].
    exact (sort_not_variable _ _ _ E).
Qed.

Inductive path {n} (s : expr n) : expr n -> Type :=
| stay : path s s
| more t u : path s t -> position_step t u -> path s u.
Arguments stay {n} _.
Arguments more {n s t u} _ _.

Lemma replay n (s t : expr n) (p : path s t) :
  forall G T g, judgment G s T g -> judgment G t T g.
Proof. induction p; eauto using preserve. Defined.

Corollary probe_cannot_stop s t (p : path s t) :
  judgment probe_context s X 0 -> head_step t = None -> False.
Proof. intros D S; eapply terminal; [apply probe_sorts|exact S|exact (replay _ _ _ p _ _ _ D)]. Qed.

Fixpoint normal {n} (s : expr n) : bool :=
  match s with
  | abstraction _ t => normal t
  | application f u => (normal f && normal u && negb (is_abs f))%bool
  | _ => true
  end.

Lemma normal_stops n (s : expr n) : normal s = true -> head_step s = None.
Proof.
  induction s; try reflexivity.
  cbn [normal]; rewrite !Bool.andb_true_iff, Bool.negb_true_iff.
  intros [[F U] L]; specialize (IHs1 F); destruct s1; try reflexivity; try discriminate.
  change (option_map (fun g => application g s2) (head_step (application s1_1 s1_2)) = None); now rewrite IHs1.
Qed.
