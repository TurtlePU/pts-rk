(** An auxiliary, scoped decoration of annotated syntax.  A beta step in this
    device checks the two product grades on the application against those on
    the lambda.  Its non-erasing pass retains the discarded annotation and
    argument.  None of the definitions changes original typing or reduction.
    Coverage of original computations by matching decorations is a separate
    obligation. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
  PositiveNormalizationMemorySubstitution PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryBounds PositiveNormalizationReductionProfile.

Module MatchedGradeDevelopment.

Definition product_grade a b := Nat.max (S a) b.

Inductive term (n : nat) : Type :=
| GSort : nat -> term n
| GVar : Fin n -> term n
| GPi : nat -> term n -> term (S n) -> term n
| GLam : nat -> nat -> term n -> term (S n) -> term n
| GApp : nat -> nat -> term n -> term n -> term n
| GKeep : term n -> term n -> term n.
Arguments GSort {n} _.
Arguments GVar {n} _.
Arguments GPi {n} _ _ _.
Arguments GLam {n} _ _ _ _.
Arguments GApp {n} _ _ _ _.
Arguments GKeep {n} _ _.

Definition extend {n} (G : Fin n -> nat) (a : nat) := fin_match a G.

Fixpoint grade {n} (G : Fin n -> nat) (t : term n) : nat :=
  match t with
  | GSort _ | GPi _ _ _ => 0
  | GVar i => G i
  | GLam a b _ _ => product_grade a b
  | GApp _ b _ _ => b
  | GKeep s _ => grade G s
  end.

Fixpoint valid {n} (G : Fin n -> nat) (t : term n) : Prop :=
  match t with
  | GSort _ | GVar _ => True
  | GPi a A B => valid G A /\ valid (extend G a) B
  | GLam a b A s => valid G A /\ valid (extend G a) s /\ grade (extend G a) s = b
  | GApp a b f u => valid G f /\ valid G u /\
                    grade G f = product_grade a b /\ grade G u = a
  | GKeep s m => valid G s /\ valid G m
  end.

Fixpoint ren {m n} (rho : Fin m -> Fin n) (t : term m) : term n :=
  match t with
  | GSort r => GSort r | GVar i => GVar (rho i)
  | GPi a A B => GPi a (ren rho A) (ren (weak rho) B)
  | GLam a b A s => GLam a b (ren rho A) (ren (weak rho) s)
  | GApp a b f u => GApp a b (ren rho f) (ren rho u)
  | GKeep s m => GKeep (ren rho s) (ren rho m)
  end.

Definition lift {m n} (sigma : Fin m -> term n) : Fin (S m) -> term (S n) :=
  fin_match (GVar fzero) (fun i => ren fsucc (sigma i)).

Fixpoint repl {m n} (sigma : Fin m -> term n) (t : term m) : term n :=
  match t with
  | GSort r => GSort r | GVar i => sigma i
  | GPi a A B => GPi a (repl sigma A) (repl (lift sigma) B)
  | GLam a b A s => GLam a b (repl sigma A) (repl (lift sigma) s)
  | GApp a b f u => GApp a b (repl sigma f) (repl sigma u)
  | GKeep s m => GKeep (repl sigma s) (repl sigma m)
  end.

Definition single {n} (s : term (S n)) (u : term n) :=
  repl (fin_match u (fun i => GVar i)) s.

Lemma ren_grade m (t : term m) : forall n (rho : Fin m -> Fin n) G D,
  (forall i, D (rho i) = G i) -> grade D (ren rho t) = grade G t.
Proof. induction t; intros; cbn [ren grade]; auto. Qed.

Lemma weak_grades m n (rho : Fin m -> Fin n) G D a :
  (forall i, D (rho i) = G i) ->
  forall i, extend D a (weak rho i) = extend G a i.
Proof. intros H i; dependent elimination i; cbn [extend weak fin_match]; [reflexivity|apply H]. Qed.

Lemma ren_valid m (t : term m) : forall n (rho : Fin m -> Fin n) G D,
  (forall i, D (rho i) = G i) -> valid G t -> valid D (ren rho t).
Proof.
  induction t; intros k rho G D E H; cbn [valid ren] in *;
    intuition eauto using ren_grade, weak_grades, eq_trans.
Qed.

Definition images {m n} (G : Fin m -> nat) (D : Fin n -> nat)
    (sigma : Fin m -> term n) :=
  forall i, valid D (sigma i) /\ grade D (sigma i) = G i.

Lemma lift_images m n G D (sigma : Fin m -> term n) a :
  images G D sigma -> images (extend G a) (extend D a) (lift sigma).
Proof.
  intros H i; dependent elimination i as [fzero|fsucc i]; cbn [lift fin_match].
  - split; [exact I|reflexivity].
  - destruct (H i) as [HV HE]; split.
    + eapply ren_valid; [reflexivity|exact HV].
    + rewrite (ren_grade _ _ _ _ D (extend D a)) by reflexivity. exact HE.
Qed.

Lemma repl_grade m (t : term m) : forall n (sigma : Fin m -> term n) G D,
  images G D sigma -> grade D (repl sigma t) = grade G t.
Proof.
  induction t; intros k sigma G D H; cbn [repl grade]; try reflexivity; auto.
  apply H.
Qed.

Lemma repl_valid m (t : term m) : forall n (sigma : Fin m -> term n) G D,
  images G D sigma -> valid G t -> valid D (repl sigma t).
Proof.
  induction t; intros k sigma G D E H; cbn [valid repl] in *;
    try solve [apply E]; intuition eauto using repl_grade, lift_images, eq_trans.
Qed.

Lemma single_images n G a (u : term n) :
  valid G u -> grade G u = a -> images (extend G a) G (fin_match u (fun i => GVar i)).
Proof.
  intros H E i; dependent elimination i; cbn [fin_match]; split; try assumption; first [exact I|reflexivity].
Qed.

Definition same (a b c d : nat) := (a =? c) && (b =? d).
Lemma same_true a b c d : same a b c d = true -> a = c /\ b = d.
Proof. unfold same; rewrite andb_true_iff, !Nat.eqb_eq; trivial. Qed.

Fixpoint matches {n} a b (t : term n) : bool :=
  match t with
  | GLam c d _ _ => same a b c d
  | GKeep s _ => matches a b s
  | _ => false
  end.

Lemma matches_grade n G (t : term n) : forall a b,
  matches a b t = true -> grade G t = product_grade a b.
Proof.
  induction t; intros x y H; cbn [matches grade] in *; try discriminate; auto.
  apply same_true in H as [-> ->]; reflexivity.
Qed.

Fixpoint bounded {n} k (t : term n) : Prop :=
  match t with
  | GSort _ | GVar _ => True
  | GPi _ A B | GLam _ _ A B | GKeep A B => bounded k A /\ bounded k B
  | GApp a b f u => bounded k f /\ bounded k u /\
                    (matches a b f = true -> product_grade a b <= k)
  end.

Lemma matches_ren m (t : term m) : forall n (rho : Fin m -> Fin n) a b,
  matches a b (ren rho t) = matches a b t.
Proof. induction t; intros; cbn [ren matches]; auto. Qed.

Lemma ren_bounded m (t : term m) : forall n (rho : Fin m -> Fin n) k,
  bounded k t -> bounded k (ren rho t).
Proof.
  induction t; intros k rho j H; cbn [ren bounded] in *; try rewrite matches_ren;
    intuition eauto.
Qed.

(** Every matching head created by a replacement comes from an image of the
    simultaneous substitution. This includes a head exposed through memories. *)
Lemma repl_head m (t : term m) : forall n (sigma : Fin m -> term n) a b,
  matches a b (repl sigma t) = true -> matches a b t = true \/
  exists i, matches a b (sigma i) = true.
Proof.
  induction t; intros k sigma x y H; cbn [repl matches] in *; try discriminate; eauto.
Qed.

Definition bounded_images {m n} k (sigma : Fin m -> term n) :=
  forall i, bounded k (sigma i) /\
    forall a b, matches a b (sigma i) = true -> product_grade a b <= k.

Lemma lift_bounded_images m n k (sigma : Fin m -> term n) :
  bounded_images k sigma -> bounded_images k (lift sigma).
Proof.
  intros H i; dependent elimination i as [fzero|fsucc i]; cbn [lift fin_match].
  - split; [exact I|discriminate].
  - destruct (H i) as [HB HH]; split; [now apply ren_bounded|].
    intros a b; rewrite matches_ren; apply HH.
Qed.

Lemma repl_bounded m (t : term m) : forall n k (sigma : Fin m -> term n),
  bounded_images k sigma -> bounded k t -> bounded k (repl sigma t).
Proof.
  induction t; intros k j sigma E H; cbn [repl bounded] in *;
    try solve [apply E]; try solve [intuition eauto using lift_bounded_images].
  destruct H as [HF [HU HH]]; repeat split; eauto.
  intro HE; destruct (repl_head _ _ _ _ _ _ HE) as [HM|[i HM]]; [auto|].
  exact (proj2 (E i) _ _ HM).
Qed.

Theorem single_bounded n G k (s : term (S n)) u :
  bounded k s -> bounded k u -> grade G u <= k -> bounded k (single s u).
Proof.
  intros HS HU Hgr; apply repl_bounded; [|exact HS].
  intro i; dependent elimination i; cbn [fin_match].
  - split; [exact HU|]. intros a b HM; now rewrite <- (matches_grade _ G _ _ _ HM).
  - split; [exact I|discriminate].
Qed.

(** A successful contraction retains the original annotation, the argument,
    and a marker, as in the original non-erasing memory pass. The labels on
    a mismatched application remain available for inspection. *)
Fixpoint apply_head {n} a b (f u : term n) : term n :=
  match f with
  | GLam c d A s =>
      if same a b c d then GKeep (GKeep (GKeep (single s u) A) u) (GSort 0)
      else GApp a b f u
  | GKeep h m => GKeep (apply_head a b h u) m
  | _ => GApp a b f u
  end.

Fixpoint develop {n} (t : term n) : term n :=
  match t with
  | GSort r => GSort r | GVar i => GVar i
  | GPi a A B => GPi a (develop A) (develop B)
  | GLam a b A s => GLam a b (develop A) (develop s)
  | GApp a b f u => apply_head a b (develop f) (develop u)
  | GKeep s m => GKeep (develop s) (develop m)
  end.

Lemma valid_application n G a b (f u : term n) :
  valid G f -> valid G u -> grade G f = product_grade a b -> grade G u = a ->
  valid G (GApp a b f u) /\ grade G (GApp a b f u) = b.
Proof. cbn [valid grade]; auto. Qed.

Lemma apply_valid n (f : term n) : forall G a b u,
  valid G f -> valid G u -> grade G f = product_grade a b -> grade G u = a ->
  valid G (apply_head a b f u) /\ grade G (apply_head a b f u) = b.
Proof.
  induction f as [n r|n i|n c A IHA B IHB|n c d A IHA s IHs|
                  n c d h IHh v IHv|n h IHh m IHm];
    intros G a b u HF HU EF EU; cbn [apply_head];
    try solve [now apply valid_application].
  - destruct (same a b c d) eqn:E; [|now apply valid_application].
    apply same_true in E as [-> ->]. destruct HF as [HA [HS ES]].
    pose proof (single_images _ _ _ _ HU EU) as HE.
    cbn [valid grade]; unfold single; repeat split; auto.
    + eapply repl_valid; eauto.
    + rewrite (repl_grade _ _ _ _ _ _ HE); exact ES.
  - destruct HF as [HH HM]. destruct (IHh _ _ _ _ HH HU EF EU) as [HV EQ].
    cbn [valid grade]; auto.
Qed.

Theorem develop_valid n (t : term n) : forall G, valid G t ->
  valid G (develop t) /\ grade G (develop t) = grade G t.
Proof.
  induction t as [n r|n i|n a A IHA B IHB|n a b A IHA s IHs|
                  n a b f IHf u IHu|n s IHs m IHm]; intros G H;
    cbn [develop valid grade] in *.
  - auto.
  - auto.
  - destruct H as [HA HB]; destruct (IHA _ HA), (IHB _ HB); auto.
  - destruct H as [HA [HS ES]]; destruct (IHA _ HA), (IHs _ HS); intuition congruence.
  - destruct H as [HF [HU [EF EU]]]; destruct (IHf _ HF), (IHu _ HU).
    apply apply_valid; congruence.
  - destruct H as [HS HM]; destruct (IHs _ HS), (IHm _ HM); auto.
Qed.

Lemma apply_exposes_only_by_contraction n (f : term n) : forall a b u x y,
  matches x y (apply_head a b f u) = true -> matches a b f = true.
Proof.
  induction f; intros a b u x y H; cbn [apply_head matches] in *;
    try discriminate; eauto.
  destruct (same a b n0 n1); [reflexivity|discriminate].
Qed.

(** A head appearing in this pass either was visible at the same pair
    already or has grade bounded by a redex in the input.  This accounts
    for a lambda exposed by developing a function before its application. *)
Theorem develop_head n (t : term n) : forall G k a b,
  valid G t -> bounded k t -> matches a b (develop t) = true ->
  matches a b t = true \/ product_grade a b <= k.
Proof.
  induction t as [n r|n i|n c A IHA B IHB|n c d A IHA s IHs|
                  n c d f IHf u IHu|n s IHs m IHm];
    intros G k a b HV HK HH; cbn [develop matches] in *; try discriminate; auto.
  - destruct HV as [HF [HU [EF EU]]]. destruct HK as [BF [BU Root]].
    pose proof (apply_exposes_only_by_contraction _ _ _ _ _ _ _ HH) as HC.
    assert (Hcd : product_grade c d <= k).
    { destruct (IHf _ _ _ _ HF BF HC); auto. }
    pose proof (proj2 (develop_valid _ (GApp c d f u) G
      (conj HF (conj HU (conj EF EU))))) as E.
    change (grade G (apply_head c d (develop f) (develop u)) = d) in E.
    rewrite (matches_grade _ G _ _ _ HH) in E.
    right; unfold product_grade in Hcd; lia.
  - destruct HV as [HS HM]; destruct HK as [BS BM]; eapply IHs; eauto.
Qed.

Lemma bounded_stuck n k a b (f u : term n) :
  bounded k f -> bounded k u -> matches a b f = false -> bounded k (GApp a b f u).
Proof. intros HF HU H; cbn [bounded]; rewrite H; split; [exact HF|split; [exact HU|discriminate]]. Qed.

Lemma apply_bounded n (f : term n) : forall G a b u k,
  bounded k f -> bounded k u -> grade G u = a ->
  (matches a b f = true -> product_grade a b <= S k) ->
  bounded k (apply_head a b f u).
Proof.
  induction f as [n r|n i|n c A IHA B IHB|n c d A IHA s IHs|
                  n c d h IHh v IHv|n h IHh m IHm];
    intros G a b u k HF HU EU HR; cbn [apply_head];
    try solve [apply bounded_stuck; [exact HF|exact HU|reflexivity]].
  - cbn [matches] in HR. destruct (same a b c d) eqn:E.
    + specialize (HR eq_refl); destruct HF as [HA HS].
      cbn [bounded]; repeat split; try assumption.
      eapply (single_bounded _ G); [exact HS|exact HU|].
      unfold product_grade in HR; lia.
    + change (bounded k (GLam c d A s) /\ bounded k u /\
              (same a b c d = true -> product_grade a b <= k)).
      rewrite E; split; [exact HF|split; [exact HU|discriminate]].
  - destruct HF as [HH HM]; cbn [bounded]; split; [eapply IHh; eauto|exact HM].
Qed.

Theorem develop_descends n (t : term n) : forall G k,
  valid G t -> bounded (S k) t -> bounded k (develop t).
Proof.
  induction t as [n r|n i|n a A IHA B IHB|n a b A IHA s IHs|
                  n a b f IHf u IHu|n s IHs m IHm];
    intros G k HV HK; cbn [develop bounded valid] in *; try exact I.
  - destruct HV, HK; split; eauto.
  - destruct HV as [HA [HS ES]], HK; split; eauto.
  - destruct HV as [HF [HU [EF EU]]], HK as [BF [BU Root]].
    eapply apply_bounded; [eauto|eauto| |].
    + rewrite (proj2 (develop_valid _ _ _ HU)); exact EU.
    + intro HH; destruct (develop_head _ _ _ _ _ _ HF BF HH); auto.
  - destruct HV, HK; split; eauto.
Qed.

Fixpoint rounds {n} k (t : term n) : term n :=
  match k with 0 => t | S j => rounds j (develop t) end.

Theorem rounds_zero n k (t : term n) G :
  valid G t -> bounded k t -> bounded 0 (rounds k t).
Proof.
  revert t; induction k; intros t HV HB; cbn [rounds]; auto.
  apply IHk; [exact (proj1 (develop_valid _ _ _ HV))|eapply develop_descends; eauto].
Qed.

Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemorySubstitution.PositiveNormalizationMemorySubstitution
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile.

Fixpoint forget {n} (t : term n) : memory n :=
  match t with
  | GSort r => MSort r | GVar i => MVar i
  | GPi _ A B => MPi (forget A) (forget B)
  | GLam _ _ A s => MLam (forget A) (forget s)
  | GApp _ _ f u => MApp (forget f) (forget u)
  | GKeep s m => Keep (forget s) (forget m)
  end.

Lemma forget_ren m (t : term m) : forall n (rho : Fin m -> Fin n),
  forget (ren rho t) = memory_rename rho (forget t).
Proof. induction t; intros; cbn [forget ren memory_rename]; congruence. Qed.

Lemma forget_lift m n (sigma : Fin m -> term n) i :
  forget (lift sigma i) = memory_transpose (fun j => forget (sigma j)) i.
Proof.
  dependent elimination i; cbn [lift memory_transpose fin_match]; [reflexivity|].
  unfold memory_shift; apply forget_ren.
Qed.

Theorem forget_repl m (t : term m) : forall n (sigma : Fin m -> term n),
  forget (repl sigma t) = memory_replace (fun i => forget (sigma i)) (forget t).
Proof.
  induction t; intros; cbn [forget repl memory_replace];
    try rewrite IHt1; try rewrite IHt2; try reflexivity.
  all: f_equal; apply memory_replace_ext, forget_lift.
Qed.

Lemma forget_single n (s : term (S n)) u :
  forget (single s u) = memory_subst (forget s) (forget u).
Proof.
  unfold single, memory_subst; rewrite forget_repl; apply memory_replace_ext.
  intro i; dependent elimination i; reflexivity.
Qed.

Lemma forget_apply_reduces n (f : term n) : forall a b u,
  memory_reduces n (MApp (forget f) (forget u)) (forget (apply_head a b f u)).
Proof.
  induction f as [n r|n i|n c A IHA B IHB|n c d A IHA s IHs|
                  n c d h IHh v IHv|n h IHh m IHm]; intros a b u;
    cbn [apply_head forget]; try constructor.
  - destruct (same a b c d); [|constructor].
    cbn [forget]; rewrite forget_single; apply rtc_in; exists 1; constructor.
  - transitivity (Keep (MApp (forget h) (forget u)) (forget m)).
    + apply rtc_in; exists 0; constructor.
    + apply reduces_keep; [apply IHh|constructor].
Qed.

Theorem forget_develop_reduces n (t : term n) :
  memory_reduces n (forget t) (forget (develop t)).
Proof.
  induction t; cbn [forget develop]; try constructor;
    try solve [apply reduces_pi; assumption | apply reduces_lam; assumption |
               apply reduces_keep; assumption].
  eapply rtc_trans; [apply reduces_app; eassumption|apply forget_apply_reduces].
Qed.

Lemma forget_rounds_reduces n k (t : term n) :
  memory_reduces n (forget t) (forget (rounds k t)).
Proof.
  revert t; induction k; intros; cbn [rounds]; [constructor|].
  eapply rtc_trans; [apply forget_develop_reduces|apply IHk].
Qed.

Lemma apply_nodes n (f : term n) : forall a b u,
  memory_nodes (forget (apply_head a b f u)) <=
  memory_nodes (memory_apply (forget f) (forget u)).
Proof.
  induction f as [n r|n i|n c A IHA B IHB|n c d A IHA s IHs|
                  n c d h IHh v IHv|n h IHh m IHm]; intros a b u;
    cbn [apply_head forget memory_apply]; try reflexivity.
  - destruct (same a b c d); cbn [forget].
    + rewrite forget_single; reflexivity.
    + pose proof (beta_nodes_strict _ (forget A) (forget s) (forget u)); lia.
  - cbn [memory_nodes]; specialize (IHh a b u); lia.
Qed.

Theorem develop_nodes n (t : term n) :
  memory_nodes (forget (develop t)) <= 2^(2*memory_nodes (forget t)).
Proof.
  induction t; cbn [develop forget memory_nodes]; try (cbn; lia).
  all: try solve [pose proof (exponential_join (2*memory_nodes (forget t1))
    (2*memory_nodes (forget t2)) ltac:(pose proof (memory_nodes_positive _ (forget t1)); lia)
    ltac:(pose proof (memory_nodes_positive _ (forget t2)); lia));
    assert (2^S(2*memory_nodes (forget t1)+2*memory_nodes (forget t2)) <=
      2^(2*(1+memory_nodes (forget t1)+memory_nodes (forget t2))))
      by (apply Nat.pow_le_mono_r; lia); lia].
  eapply Nat.le_trans; [apply apply_nodes|].
  eapply Nat.le_trans; [apply memory_apply_nodes|].
  replace (2*(1+memory_nodes (forget t1)+memory_nodes (forget t2))) with
    (2+2*memory_nodes (forget t1)+2*memory_nodes (forget t2)) by lia.
  rewrite !Nat.pow_add_r; cbn [Nat.pow]; nia.
Qed.

Lemma develop_scaled n (t : term n) :
  2*memory_nodes (forget (develop t))+2 <= 2^(2*memory_nodes (forget t)+2).
Proof.
  pose proof (develop_nodes _ t).
  pose proof (Nat.pow_nonzero 2 (2*memory_nodes (forget t)) ltac:(lia)).
  rewrite Nat.pow_add_r; cbn [Nat.pow]; nia.
Qed.

Theorem rounds_scaled n k (t : term n) :
  2*memory_nodes (forget (rounds k t))+2 <= tower k (2*memory_nodes (forget t)+2).
Proof.
  revert t; induction k; intro t; cbn [rounds tower]; [lia|].
  eapply Nat.le_trans; [apply IHk|].
  rewrite <- tower_power; apply tower_monotone, develop_scaled.
Qed.

(** Only the grade-zero endpoint must have no mismatched beta head. The
    preceding guarded passes are ordinary reductions regardless of mismatch.
    One cleanup pass moves any remaining administrative Keep heads. *)
Fixpoint compatible {n} a b (f : term n) : Prop :=
  match f with
  | GLam c d _ _ => same a b c d = true
  | GKeep s _ => compatible a b s
  | _ => True
  end.

Fixpoint aligned {n} (t : term n) : Prop :=
  match t with
  | GSort _ | GVar _ => True
  | GPi _ A B | GLam _ _ A B | GKeep A B => aligned A /\ aligned B
  | GApp a b f u => aligned f /\ aligned u /\ compatible a b f
  end.

Fixpoint lambda_head {n} (t : term n) : bool :=
  match t with GLam _ _ _ _ => true | GKeep s _ => lambda_head s | _ => false end.

Lemma compatible_matches n (t : term n) : forall a b,
  compatible a b t -> lambda_head t = true -> matches a b t = true.
Proof. induction t; intros; cbn [compatible lambda_head matches] in *; try discriminate; auto. Qed.

Lemma cleanup_apply n (f : term n) : forall a b u,
  lambda_head f = false -> memory_normal (forget f) = true ->
  memory_normal (forget u) = true -> memory_normal (forget (apply_head a b f u)) = true.
Proof.
  induction f; intros a b u HL HF HU; cbn [lambda_head] in HL;
    cbn [apply_head forget]; try discriminate;
    try solve [change ((memory_normal (forget _) && memory_normal (forget _)) && true = true);
               rewrite HF, HU; reflexivity].
  all: cbn [forget memory_normal memory_head_plain] in *.
  all: try solve [rewrite HU; reflexivity | rewrite HF, HU; reflexivity].
  apply andb_true_iff in HF as [H1 H2]. rewrite (IHf1 _ _ _ HL H1 HU), H2; reflexivity.
Qed.

Lemma zero_cleanup n (t : term n) : forall G,
  valid G t -> bounded 0 t -> aligned t ->
  memory_normal (forget (develop t)) = true /\ lambda_head (develop t) = lambda_head t.
Proof.
  induction t as [n r|n i|n a A IHA B IHB|n a b A IHA s IHs|
                  n a b f IHf u IHu|n s IHs m IHm]; intros G HV HK HE;
    cbn [develop forget memory_normal lambda_head] in *; try solve [auto].
  - destruct HV as [HA HB], HK as [BA BB], HE as [EA EB].
    rewrite (proj1 (IHA _ HA BA EA)), (proj1 (IHB _ HB BB EB)); auto.
  - destruct HV as [HA [HS ES]], HK as [BA BS], HE as [EA ET].
    rewrite (proj1 (IHA _ HA BA EA)), (proj1 (IHs _ HS BS ET)); auto.
  - destruct HV as [HF [HU [EF EU]]], HK as [BF [BU HR]], HE as [AF [AU HC]].
    destruct (IHf _ HF BF AF) as [NF LF], (IHu _ HU BU AU) as [NU LU].
    assert (LH : lambda_head f = false).
    { destruct (lambda_head f) eqn:E; [|reflexivity].
      specialize (HR (compatible_matches _ _ _ _ HC E)). unfold product_grade in HR; lia. }
    rewrite LH in LF. split; [apply cleanup_apply; assumption|].
    clear -LF. revert LF. generalize (develop f); intro h; induction h;
      cbn [lambda_head apply_head]; auto; discriminate.
  - destruct HV as [HS HM], HK as [BS BM], HE as [ES EM].
    destruct (IHs _ HS BS ES) as [NS LS], (IHm _ HM BM EM) as [NM LM].
    rewrite NS, NM; auto.
Qed.

Theorem endpoint_profile n k G (t : term n) :
  valid G t -> bounded k t -> aligned (rounds k t) ->
  let cap := tower (S k) (2*memory_nodes (forget t)+2) in
  Profile (erase (forget t)) cap cap.
Proof.
  intros HV HB HA cap.
  assert (VR : valid G (rounds k t)).
  { clear -HV. revert t HV; induction k; cbn [rounds]; auto.
    intros t H; apply IHk; exact (proj1 (develop_valid _ _ _ H)). }
  pose proof (rounds_zero _ _ _ _ HV HB) as HZ.
  pose proof (proj1 (zero_cleanup _ _ _ VR HZ HA)) as HN.
  assert (HR : memory_reduces n (forget t) (forget (develop (rounds k t)))).
  { eapply rtc_trans; [apply forget_rounds_reduces|apply forget_develop_reduces]. }
  pose proof (normal_memory_profile _ _ _ HR HN) as HP.
  assert (HC : memory_nodes (forget (develop (rounds k t))) <= cap).
  { unfold cap; cbn [tower]. eapply Nat.le_trans; [apply develop_nodes|].
    apply Nat.pow_le_mono_r; pose proof (rounds_scaled _ k t); lia. }
  eapply profile_mono; [exact HC|exact HC|exact HP].
Qed.

End MatchedGradeDevelopment.
Print Assumptions MatchedGradeDevelopment.single_bounded.
Print Assumptions MatchedGradeDevelopment.develop_head.
Print Assumptions MatchedGradeDevelopment.develop_descends.
Print Assumptions MatchedGradeDevelopment.rounds_zero.
Print Assumptions MatchedGradeDevelopment.forget_develop_reduces.
Print Assumptions MatchedGradeDevelopment.rounds_scaled.
Print Assumptions MatchedGradeDevelopment.endpoint_profile.
