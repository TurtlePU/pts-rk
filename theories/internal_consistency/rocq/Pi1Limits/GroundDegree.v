(** Degrees of applications of a fixed stock of closed monomorphic terms.
    All ranks below are witnessed by the original annotated PTS judgment.
    Product formation, lambda types and the domains of applications are
    included even in annotations and in subterms which are not redexes. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Inversions Preservation.
From PTSrk.NormalizationComplexity Require Import RedexRanks Safety.
From Interpretation_of_R Require Import DirectRKernel DirectRCheck.
Import Core RkCheck.
Unset Implicit Arguments.

Definition ranks {n} (G : Ctx nat n) (t : Term nat n) cap :=
  forall r, TypeRank G t r -> r <= cap.

Fixpoint inside {n} (G : Ctx nat n) (t : Term nat n) cap : Prop :=
  match t with
  | Π A B => (forall r, Typed G (Π A B) (𝓤 r) -> r <= cap) /\
             inside G A cap /\ inside (G & A) B cap
  | lam A b => ranks G (lam A b) cap /\ inside G A cap /\ inside (G & A) b cap
  | app f u => ranks G f cap /\ inside G f cap /\ inside G u cap
  | _ => True
  end.

Definition bounded {n} (G : Ctx nat n) (t : Term nat n) cap :=
  ranks G t cap /\ inside G t cap.

Lemma semantic n (t : Term nat n) G cap : inside G t cap -> RedexBound G t cap.
Proof.
  intro H. apply safe_to_bound. revert G H. induction t; cbn [inside RankSafe];
    intros G H; try exact I; destruct H as [root [left right]]; auto.
Qed.

Definition fits (s : answer nat) cap :=
  match s with Accepted r => r <=? cap | _ => false end.
Definition rank_check {n} fuel (G : Ctx nat n) t :=
  bind (infer fuel G t) (form fuel G).

Fixpoint check_inside {n} fuel (G : Ctx nat n) (t : Term nat n) cap :=
  match t with
  | Π A B => fits (form fuel G (Π A B)) cap &&
             (check_inside fuel G A cap && check_inside fuel (G & A) B cap)
  | lam A b => fits (rank_check fuel G (lam A b)) cap &&
             (check_inside fuel G A cap && check_inside fuel (G & A) b cap)
  | app f u => fits (rank_check fuel G f) cap &&
             (check_inside fuel G f cap && check_inside fuel G u cap)
  | _ => true
  end.
Definition check_atom fuel (t : Term nat 0) cap :=
  fits (rank_check fuel ε t) cap && check_inside fuel ε t cap.

Lemma fits_read a cap : fits a cap = true -> exists r, a = Accepted r /\ r <= cap.
Proof. destruct a; try discriminate. simpl; intro H; eexists; split; [reflexivity|now apply Nat.leb_le]. Qed.

Lemma rank_read n fuel (G : Ctx nat n) t cap :
  @wf nat RankSorts n G -> fits (rank_check fuel G t) cap = true -> ranks G t cap.
Proof.
  intros wfG [r [read lim]]%fits_read q Hq. unfold rank_check in read.
  apply bind_ok in read as [A [term ty]].
  replace q with r; [exact lim|].
  exact (type_rank_unique G t r q wfG (ex_intro _ A (conj
    (infer_sound fuel t G A wfG term) (form_sound fuel G A r wfG ty))) Hq).
Qed.

Lemma inside_read n (t : Term nat n) fuel cap : forall G T,
  @wf nat RankSorts n G -> Typed G t T -> check_inside fuel G t cap = true ->
  inside G t cap.
Proof.
  induction t as [n i|n A left B right|n i|n A left b right|n f left u right];
    intros G T wfG typed checked; cbn [inside check_inside] in *; try exact I;
    apply andb_true_iff in checked as [head kids]; apply andb_true_iff in kids as [l r].
  - destruct (Π_inversion RankSorts _ _ _ typed) as (i & j & k & rule & dom & cod & eq).
    destruct (fits_read _ _ head) as [s [rs bound]]. split.
    + intros q Hq. replace q with s; [exact bound|].
      eapply sort_rank_unique; [eapply form_sound; eassumption|exact Hq].
    + split; [eapply left|eapply right]; eauto using wf_cons.
  - destruct (λ_inversion RankSorts _ _ _ typed) as (i & B & dom & body & eq).
    split; [eapply rank_read; eassumption|]. split; [eapply left|eapply right]; eauto using wf_cons.
  - destruct (app_inversion RankSorts _ _ _ typed) as (U & V & fn & arg & eq).
    split; [eapply rank_read; eassumption|]. split; [eapply left|eapply right]; eauto.
Qed.

Lemma atom_sound fuel t cap T :
  check_atom fuel t cap = true -> Typed ε t T -> bounded ε t cap.
Proof.
  intros [root nodes]%andb_true_iff H; split;
    [eapply rank_read|eapply inside_read]; eauto using wf_empty.
Qed.

Inductive applications (stock : list (Term nat 0)) : Term nat 0 -> Prop :=
| constant t : In t stock -> applications stock t
| apply_two f u : applications stock f -> applications stock u -> applications stock (app f u).

Theorem application_bound stock fuel cap
 (certified : forall t, In t stock -> check_atom fuel t cap = true) :
 forall t, applications stock t -> forall T, Typed ε t T -> bounded ε t cap.
Proof.
  intros t tree. induction tree as [t has|f u ft ihf ut ihu]; intros T typed.
  - eapply atom_sound; eauto.
  - destruct (app_inversion RankSorts _ _ _ typed) as (U & V & fn & arg & eq).
    destruct (ihf _ fn) as [head fs]. destruct (ihu _ arg) as [_ us].
    split; [|exact (conj head (conj fs us))].
    intros q qr. destruct (typing_type_rank _ _ _ wf_empty fn) as [r rr].
    eapply Nat.le_trans; [eapply application_rank_le_function; eauto using wf_empty|exact (head r rr)].
Qed.

Print Assumptions semantic.
Print Assumptions application_bound.
