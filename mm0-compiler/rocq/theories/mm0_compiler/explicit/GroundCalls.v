From Stdlib Require Import List Bool Arith.PeanoNat Lia.
Local Open Scope bool_scope.
From PTSrk Require Import Syntax Context Typing Ranks AbstractRewriting Congruence Reduction.
From Equations Require Import Equations.
From PTSrk.ExplicitPTS Require Import Judgment TheoremFile.
From PTSrk.NormalizationComplexity Require Morphisms.
From PTSrk.Combinatory Require NativeCanonicity.
From PTSrk.MM0Compiler.Explicit Require Import Sharing.
From PTSrk.MM0Compiler.Explicit Require Ground Chain ChainCuts.

(** A public Horn signature numbers atoms and declarations independently.
    Each rule uses its own realizer, even when two declarations coincide. *)
Definition row := (list nat * nat)%type.
Fixpoint curry {n} (A : nat -> Term nat n) xs b := match xs with
  | nil => A b | a::r => arr (A a) (curry A r b) end.
Definition calls {n} (f : Term nat n) ps := fold_left (@app nat n) ps f.
Lemma calls_typed {n} (G : Ctx nat n) A xs b f ps :
  G ⊢ f ⇐ curry A xs b -> Forall2 (fun a p => G ⊢ p ⇐ A a) xs ps ->
  G ⊢ calls f ps ⇐ A b.
Proof. intros F H. revert f F. induction H; cbn; intros; eauto using Chain.call. Qed.

(** The public worklist records a hypothesis or an earlier, fully enabled
    rule for each newly reached atom. Verification of a derivation needs only
    the earlier entries, including for cyclic source signatures. *)
Inductive reason := hypothesis (i : nat) | axiom_at (i : nat).
Definition plan := list (nat * reason).
Section Reach.
Variable D : nat -> option row.
Variable H : list nat.
Inductive justified : plan -> Prop :=
| begin_plan : justified nil
| add_hyp p a i : justified p -> nth_error H i = Some a ->
    justified ((a,hypothesis i)::p)
| fire p xs a i : justified p -> D i = Some (xs,a) ->
    Forall (fun x => In x (map fst p)) xs -> justified ((a,axiom_at i)::p).
Section Model.
Context {n} (G : Ctx nat n) (A law hyp : nat -> Term nat n).
Hypothesis laws : forall i xs b, D i=Some (xs,b) -> G ⊢ law i ⇐ curry A xs b.
Hypothesis inputs : forall i a, nth_error H i=Some a -> G ⊢ hyp i ⇐ A a.
Lemma select_terms xs : Forall (fun a => exists t, G ⊢ t ⇐ A a) xs ->
  exists ps, Forall2 (fun a p => G ⊢ p ⇐ A a) xs ps.
Proof. induction 1 as [|a xs [t T] _ [ps P]]; [exists nil|exists (t::ps)]; now constructor. Qed.
Lemma plan_sound p : justified p -> forall a, In a (map fst p) -> exists t, G ⊢ t ⇐ A a.
Proof.
  induction 1 as [|p a i J IH E|p xs a i J IH E P]; cbn; intros k K; [contradiction| |].
  - destruct K as [<-|K]; [eauto|auto].
  - destruct K as [<-|K]; [|auto]. apply Forall_impl with
      (Q:=fun a => exists t, G ⊢ t ⇐ A a) in P; [|exact IH].
    destruct (select_terms _ P) as [ps W]. exists (calls (law i) ps).
    eapply calls_typed; [apply laws; eassumption|assumption].
Qed.
End Model.
End Reach.

(** An atom has carrier A and values A → A. Each remaining arrow has one
    carrier (K → K) → (L → L). All four operations below are ordinary PTS
    terms. They are the meanings assigned to the nominal globals in a model. *)
Definition endo {n} (K : Term nat n) := arr K K.
Definition ident {n} (K : Term nat n) := lam K (var fzero).
Definition box {n} (K t : Term nat n) := lam K (shift t).
Definition function {n} (K L : Term nat n) := arr (endo K) (endo L).
Definition default_fn {n} (K L : Term nat n) := box (endo K) (ident L).
Definition consume {n} (K L f p : Term nat n) := f $ default_fn K L $ p.
Lemma arrow_sort {n} (G : Ctx nat n) A B r s : G ⊢ A ⇐ 𝓤 r -> G ⊢ B ⇐ 𝓤 s ->
  G ⊢ arr A B ⇐ 𝓤 (max (S r) s).
Proof. intros H J. eapply typ_Π; [exact H|exact (weakening RankSorts _ _ A J)|reflexivity]. Qed.
Lemma ident_type {n} (G : Ctx nat n) K r : G ⊢ K ⇐ 𝓤 r -> G ⊢ ident K ⇐ endo K.
Proof. intro H. apply typ_λ with (ℓ:=r); [assumption|exact (@typ_var nat RankSorts _ _ fzero)]. Qed.
Lemma box_type {n} (G : Ctx nat n) K t T r : G ⊢ K ⇐ 𝓤 r -> G ⊢ t ⇐ T ->
  G ⊢ box K t ⇐ arr K T.
Proof. intros H J. apply typ_λ with (ℓ:=r); [exact H|now apply weakening]. Qed.
Lemma consume_typed {n} (G : Ctx nat n) K L f p r s :
  G ⊢ K ⇐ 𝓤 r -> G ⊢ L ⇐ 𝓤 s -> G ⊢ f ⇐ endo (function K L) -> G ⊢ p ⇐ endo K ->
  G ⊢ consume K L f p ⇐ endo L.
Proof. intros Kt Lt F P. eapply Chain.call; [|exact P]. eapply Chain.call; [exact F|].
  apply box_type with (r:=max (S r) r); [now apply arrow_sort|eauto using ident_type]. Qed.
Lemma box_beta {n} (K t d : Term nat n) : box K t $ d ↠ᵝ t.
Proof. eapply rtc_step; [apply step_beta|]. now rewrite cancel. Qed.
Lemma consume_box {n} (K L f p : Term nat n) :
  consume K L (box (function K L) f) p ↠ᵝ f $ p.
Proof. apply app_cong_l, box_beta. Qed.

Fixpoint carrier {n} (A : nat -> Term nat n) xs b := match xs with
  | nil => A b | a::r => function (A a) (carrier A r b) end.
Definition raised {n} (A : nat -> Term nat n) i := shift (A i).
Fixpoint wrap {n} (A d : nat -> Term nat n) xs b (f : Term nat n) : Term nat n :=
  match xs with nil => box (A b) f | a::r =>
    box (carrier A (a::r) b) (lam (endo (A a))
      (wrap (raised A) (raised d) r b (shift f $ (var fzero $ shift (d a))))) end.
Lemma replace_box {m n} (s : Fin m -> Term nat n) K t :
  replace s (box K t) = box (replace s K) (replace s t).
Proof. unfold box; cbn; now rewrite Morphisms.replace_lift_shift. Qed.
Lemma replace_carrier {m n} (s : Fin m -> Term nat n) A B xs b :
  (forall i, replace s (A i)=B i) -> replace s (carrier A xs b)=carrier B xs b.
Proof. intro E. induction xs; cbn [carrier]; [apply E|].
  unfold function,endo; now rewrite !ChainCuts.replace_arr,E,IHxs. Qed.
Lemma replace_wrap {m n} (s : Fin m -> Term nat n) A d B e xs b f :
  (forall i, replace s (A i)=B i) -> (forall i, replace s (d i)=e i) ->
  replace s (wrap A d xs b f) = wrap B e xs b (replace s f).
Proof.
  revert m n s A d B e f. induction xs as [|a r IH]; intros m n s A d B e f E J;
    cbn [wrap]; rewrite replace_box; [now rewrite E|]. rewrite (replace_carrier _ _ _ _ _ E).
  f_equal. match goal with |- _ = ?rhs =>
    change (lam (replace s (endo (A a))) (replace (transpose s)
      (wrap (raised A) (raised d) r b (shift f $ (var fzero $ shift (d a))))) = rhs) end.
  assert (V : replace s (endo (A a))=endo (B a)) by (unfold endo; now rewrite ChainCuts.replace_arr,E).
  rewrite V. f_equal.
  rewrite (IH _ _ (transpose s) (raised A) (raised d) (raised B) (raised e)).
  - match goal with |- _ = ?rhs => change (wrap (raised B) (raised e) r b
      (replace (transpose s) (shift f) $ (var fzero $ replace (transpose s) (shift (d a)))) = rhs) end.
    now rewrite !Morphisms.replace_lift_shift,J.
  - intro i; unfold raised; now rewrite Morphisms.replace_lift_shift,E.
  - intro i; unfold raised; now rewrite Morphisms.replace_lift_shift,J.
Qed.
Lemma wrap_step {n} (A d : nat -> Term nat n) a r b f p :
  consume (A a) (carrier A r b) (wrap A d (a::r) b f) p ↠ᵝ wrap A d r b (f $ (p $ d a)).
Proof.
  cbn [wrap]. eapply rtc_trans; [apply consume_box|]. eapply rtc_step; [apply step_beta|].
  unfold subst. rewrite (replace_wrap _ _ _ A d).
  - change (wrap A d r b ((shift f ◁ p) $ (p $ (shift (d a) ◁ p))) ↠ᵝ wrap A d r b (f $ (p $ d a))).
    now rewrite !cancel.
  - intro i; apply cancel.
  - intro i; apply cancel.
Qed.
Fixpoint run {n} (A : nat -> Term nat n) xs b ps (f : Term nat n) :=
  match xs,ps with a::r,p::pl => run A r b pl (consume (A a) (carrier A r b) f p)
  | _,_ => f end.
Lemma reduce_fn {n} (x y p : Term nat n) : x ↠ᵝ y -> x $ p ↠ᵝ y $ p.
Proof. intro H. apply (app_cong_par nat (fun n => RTC (step nat n))); [exact H|reflexivity]. Qed.
Lemma run_cong {n} (A : nat -> Term nat n) xs b ps (f g : Term nat n) :
  f ↠ᵝ g -> run A xs b ps f ↠ᵝ run A xs b ps g.
Proof. revert ps f g. induction xs; intros [|p ps] f g E; cbn; auto.
  apply IHxs. now apply app_cong_l,app_cong_l. Qed.
(** Every encoded argument is opened at its own source position. The
    original law may distinguish equal-typed arguments and duplicate slots. *)
Theorem ordered_premises {n} (A d : nat -> Term nat n) xs b ps f :
  length xs = length ps ->
  run A xs b (map (fun ap => box (A (fst ap)) (snd ap)) (combine xs ps)) (wrap A d xs b f)
    $ d b ↠ᵝ calls f ps.
Proof.
  revert ps f. induction xs as [|a r IH]; intros [|p ps] f L; try discriminate.
  - apply box_beta.
  - cbn [combine map fst snd run calls fold_left]. apply Nat.succ_inj in L.
    eapply rtc_trans; [apply reduce_fn,run_cong,wrap_step|].
    etransitivity; [apply IH; exact L|]. unfold calls.
    assert (F : forall qs (x y : Term nat n), x ↠ᵝ y ->
      fold_left (@app nat n) qs x ↠ᵝ fold_left (@app nat n) qs y).
    { induction qs; cbn; intros; [assumption|apply IHqs; now apply app_cong_l]. }
    apply F,Chain.reduce_operand,box_beta.
Qed.
Print Assumptions consume_typed.
Print Assumptions ordered_premises.

Lemma endo_sort {n} (G : Ctx nat n) K r : G ⊢ K ⇐ 𝓤 r -> G ⊢ endo K ⇐ 𝓤 (S r).
Proof. intro H. replace (S r) with (max (S r) r) by lia. now apply arrow_sort. Qed.
Fixpoint rank (xs : list nat) := match xs with nil => 0 | _::r => max 2 (S (rank r)) end.
Lemma carrier_sorted {n} (G : Ctx nat n) A xs b :
  (forall i, G ⊢ A i ⇐ 𝓤 0) -> G ⊢ carrier A xs b ⇐ 𝓤 (rank xs).
Proof. intro H. induction xs; cbn [carrier rank]; [apply H|].
  apply arrow_sort; apply endo_sort; auto. Qed.
Lemma shift_carrier {n} (A : nat -> Term nat n) xs b :
  shift (carrier A xs b)=carrier (raised A) xs b.
Proof. induction xs; cbn [carrier]; [reflexivity|]. unfold function,endo.
  now rewrite !shift_arr,IHxs. Qed.
Lemma shift_curry {n} (A : nat -> Term nat n) xs b :
  shift (curry A xs b)=curry (raised A) xs b.
Proof. induction xs; cbn [curry]; [reflexivity|]. now rewrite shift_arr,IHxs. Qed.
Theorem wrap_typed {n} (G : Ctx nat n) A d xs b f :
  (forall i, G ⊢ A i ⇐ 𝓤 0) -> Forall (fun i => G ⊢ d i ⇐ A i) xs ->
  G ⊢ f ⇐ curry A xs b -> G ⊢ wrap A d xs b f ⇐ endo (carrier A xs b).
Proof.
  revert n G A d f. induction xs as [|a r IH]; intros n G A d f U D F.
  - cbn [wrap carrier curry] in *. eapply box_type; eauto.
  - inversion D as [|? ? Da Dr]; subst. apply box_type with (r:=rank (a::r)); [now apply carrier_sorted|].
    apply typ_λ with (ℓ:=1); [now apply endo_sort|].
    change (G & endo (A a) ⊢ wrap (raised A) (raised d) r b
      (shift f $ (var fzero $ shift (d a))) ⇐ shift (endo (carrier A r b))).
    unfold endo at 2. rewrite shift_arr,shift_carrier. apply IH.
    + intro i; exact (weakening RankSorts _ _ (endo (A a)) (U i)).
    + eapply Forall_impl; [|exact Dr]. intros i H; exact (weakening RankSorts _ _ (endo (A a)) H).
    + rewrite <- shift_curry. eapply Chain.call with (A:=shift (A a)).
      * rewrite <- shift_arr. exact (weakening RankSorts _ _ (endo (A a)) F).
      * eapply Chain.call; [|exact (weakening RankSorts _ _ (endo (A a)) Da)].
        unfold endo. rewrite <- shift_arr. exact (@typ_var nat RankSorts _ _ fzero).
Qed.
Print Assumptions wrap_typed.

(** Arbitrary additional stock globals can be interpreted by their own
    erased proof. For a public slot we may supply any actual model inhabitant
    of its interpreted classifier, in particular the realizer above. *)
Lemma extend_model {m n} (G : Ctx nat m) (D : Ctx nat n) s T v :
  Morphisms.TypedSub G D s -> D ⊢ v ⇐ replace s T ->
  Morphisms.TypedSub (G & T) D (fin_match v s).
Proof.
  intros H V i; dependent elimination i; cbn [Context.index Context.ctx_top Context.ctx_pred fin_match].
  all: unfold shift; rewrite replace_rename.
  - exact V.
  - apply H.
Qed.
Theorem checked_body_in_model {g n} (F : file g) c T (G : Ctx nat n) s :
  checked_file (entry F c T) -> Morphisms.TypedSub (signature F) G s ->
  exists e, expand (signature F) c (fun i => i)=Some e /\ G ⊢ replace s (erase e) ⇐ replace s T.
Proof. intros [_ [e [E H]]] S. exists e; split; [assumption|].
  eapply Morphisms.typing_replace; [eapply erase_typing; exact H|exact S]. Qed.
Print Assumptions extend_model.
Print Assumptions checked_body_in_model.

(** A checkable audit of the first-firing agenda. It independently checks
    actual declaration indices, every premise occurrence and every hypothesis.
    The fixed-point test additionally witnesses completeness on misses. *)
Definition contains (xs:list nat) x := existsb (Nat.eqb x) xs.
Lemma contains_iff xs x : contains xs x=true <-> In x xs.
Proof. unfold contains. rewrite existsb_exists. split.
  - intros [y [H E]]. now apply Nat.eqb_eq in E as ->.
  - intro H. exists x; auto using Nat.eqb_refl. Qed.
Fixpoint check_plan (D:nat -> option row) H p := match p with
  | nil => true | (a,w)::prev =>
    check_plan D H prev && match w with
    | hypothesis i => match nth_error H i with Some x => Nat.eqb x a | None => false end
    | axiom_at i => match D i with Some (xs,b) =>
      Nat.eqb b a && forallb (contains (map fst prev)) xs | None => false end end end.
Theorem check_plan_sound D H p : check_plan D H p=true -> justified D H p.
Proof. induction p as [|[a [i|i]] p IH]; cbn; intros E; [constructor| |].
  all: apply Bool.andb_true_iff in E as [P E]; apply IH in P.
  - destruct (nth_error H i) as [x|] eqn:J; [|discriminate].
    apply Nat.eqb_eq in E as ->. eapply add_hyp; eassumption.
  - destruct (D i) as [[xs b]|] eqn:J; [|discriminate]. apply Bool.andb_true_iff in E as [B A].
    apply Nat.eqb_eq in B as ->. eapply fire; [exact P|exact J|]. apply Forall_forall; intros x X.
    apply contains_iff. now apply (proj1 (forallb_forall _ _) A).
Qed.
Lemma closure_complete D H found p :
  (forall i a, nth_error H i=Some a -> In a found) ->
  (forall i xs a, D i=Some (xs,a) -> Forall (fun x => In x found) xs -> In a found) ->
  justified D H p -> forall x, In x (map fst p) -> In x found.
Proof. intros B R P. induction P as [|p a i P IH E|p xs a i P IH E Y]; cbn; intros x X;
  [contradiction|destruct X as [<-|X]; eauto|].
  destruct X as [<-|X]; [|now apply IH]. apply (R i xs a E).
  apply Forall_forall; intros x X. apply IH. exact ((proj1 (Forall_forall _ _) Y) x X).
Qed.
Print Assumptions check_plan_sound.
Print Assumptions closure_complete.

Definition permitted {g} D H p a (inhabited : Term nat g) :=
  if check_plan D H p && contains (map fst p) a then inhabited
  else Ground.lift_closed (ChainCuts.claim 0 ChainCuts.none).
(** Neither the producer of the worklist nor private proof rows are trusted
    in this implication. A forged first firing or an absent goal requires a
    closed proof of the empty type, ruled out by original PTS canonicity. *)
Theorem accepted_public_goal {g n} (F : file g) c (goalType : Term nat g) p a D H
    (G : Ctx nat n) A law hyp :
  (forall i xs b, D i=Some (xs,b) -> G ⊢ law i ⇐ curry A xs b) ->
  (forall i b, nth_error H i=Some b -> G ⊢ hyp i ⇐ A b) ->
  checked_file (entry F c (permitted D H p a goalType)) -> exists t, G ⊢ t ⇐ A a.
Proof.
  intros L Y. unfold permitted. destruct (check_plan D H p && contains (map fst p) a) eqn:E.
  - apply andb_true_iff in E as [P I]. apply contains_iff in I.
    intros _. exact (plan_sound D H G A law hyp L Y p (check_plan_sound D H p P) a I).
  - intro K. destruct (Ground.realized_original _ _ _ K) as [t T].
    exfalso; exact (NativeCanonicity.NativeCanonicity.void_empty t T).
Qed.
Print Assumptions accepted_public_goal.

(** Opening a partially applied wrapper works for arbitrary representations
    of the inputs, including the result of a private lemma. *)
Theorem open_operands {n} (A d : nat -> Term nat n) xs b ps f :
  length xs = length ps ->
  run A xs b ps (wrap A d xs b f) ↠ᵝ
    box (A b) (calls f (map (fun ap => snd ap $ d (fst ap)) (combine xs ps))).
Proof.
  revert ps f. induction xs as [|a r IH]; intros [|p ps] f L; try discriminate.
  - reflexivity.
  - cbn [run combine map fst snd calls fold_left]. apply Nat.succ_inj in L.
    eapply rtc_trans; [apply run_cong,wrap_step|now apply IH].
Qed.
Print Assumptions open_operands.

(** Decode the erased subject of the *actual* final stock entry. The default
    comes from the independently checked public plan in the arbitrary model.
    The atom slot and every other slot have one simultaneous interpretation. *)
Theorem decoded_checked_subject {g n} (F : file g) c (atom : Fin g) p a D H
    (G : Ctx nat n) A law hyp s :
  (forall i xs b, D i=Some (xs,b) -> G ⊢ law i ⇐ curry A xs b) ->
  (forall i b, nth_error H i=Some b -> G ⊢ hyp i ⇐ A b) ->
  check_plan D H p=true -> contains (map fst p) a=true ->
  Morphisms.TypedSub (signature F) G s -> s atom=A a ->
  checked_file (entry F c (endo (var atom))) ->
  exists e d, expand (signature F) c (fun i=>i)=Some e /\
    G ⊢ d ⇐ A a /\ G ⊢ replace s (erase e) $ d ⇐ A a.
Proof.
  intros L Y P I S J K. apply contains_iff in I.
  destruct (plan_sound D H G A law hyp L Y p (check_plan_sound D H p P) a I) as [d T].
  destruct (checked_body_in_model _ _ _ G s K S) as [e [E V]].
  exists e,d; split; [exact E|split; [exact T|]].
  unfold endo in V. rewrite ChainCuts.replace_arr in V. cbn in V.
  rewrite J in V. eapply Chain.call; eassumption.
Qed.
Print Assumptions decoded_checked_subject.
