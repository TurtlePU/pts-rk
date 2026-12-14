(** Rank-stratified, finite certificate construction for original annotated
    terms. All helpers operate on data and return their literal computed
    outputs. Application at stage S r uses substitution at stage r;
    substitution at a stage uses that stage's application worker. Bounded
    original classifier grades justify this order without runtime typing
    evidence or an original normalization theorem.

    Correctness assumes accepted input certificates and original typing.
    Native PTS realization is separate from these external computations. *)
From Stdlib Require Import Bool.Bool PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Typing Ranks Inversions Preservation
  DefEq SN.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates.

Module PositiveNormalizationStratified.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates.

Fixpoint cut_variable (m n : nat) : Fin (S m + n) -> option (Fin (m + n)) :=
  match m as k return Fin (S k + n) -> option (Fin (k + n)) with
  | 0 => fin_match None (@Some (Fin n))
  | S k => fin_match (Some fzero)
      (fun i => option_map fsucc (cut_variable k n i))
  end.

Lemma cut_variable_selected m n (i : Fin (S m + n)) :
  cut_variable m n i = None -> i = division.
Proof.
  revert i. induction m; intros i; dependent elimination i as [fzero | fsucc i];
    simpl; intros H; auto; try discriminate.
  destruct (cut_variable m n i) eqn:E; simpl in H; try discriminate.
  f_equal. now apply IHm.
Qed.

Lemma cut_variable_unselected m n (i : Fin (S m + n)) j (u : Term nat n) :
  cut_variable m n i = Some j -> @subst_at nat m n (var i) u = var j.
Proof.
  revert i j. induction m; intros i j; dependent elimination i as [fzero | fsucc i]; simpl;
    intros H; try discriminate.
  - inversion H. reflexivity.
  - inversion H. reflexivity.
  - destruct (cut_variable m n i) eqn:E; simpl in H; try discriminate.
    inversion H; subst. change (shift (var i ◁ᵢ u) = var (fsucc f)).
    rewrite (IHm i f E). reflexivity.
Qed.

Lemma selected_substitution m n (u : Term nat n) :
  @subst_at nat m n (var division) u = rename up u.
Proof.
  induction m.
  - cbn [subst_at replace push division fin_match up]. symmetry. apply rename_id.
  - change (shift (@subst_at nat m n (var (@division m n)) u) =
      rename (@up (S m) n) u).
    rewrite IHm. apply shift_up.
Qed.

Definition atomic_or_normal := (ACert + NCert)%type.

Definition forget_atomic (d : atomic_or_normal) : NCert :=
  match d with inl a => NAtomic a | inr n => n end.


Lemma product_not_grade_zero n (G : Ctx nat n) A B :
  ~ G ⊢ Π A B ⇐ 𝓤 0.
Proof.
  intro H. destruct (Π_inversion RankSorts A (𝓤 0) B H)
    as [a [b [r [HR [HA [HB HE]]]]]].
  apply equiv_𝓤_inversion in HE.
  change (r = Nat.max (S a) b) in HR.
  subst. pose proof (Nat.le_max_l (S a) b). lia.
Qed.


Definition AppWorker := forall n, NCert -> Term nat n -> Term nat n ->
  NCert -> option NCert.
Definition SubWorker := forall m n, NCert -> Term nat (S m + n) ->
  Term nat n -> NCert -> option NCert.

Fixpoint subN_with (ap : AppWorker) (d : NCert) {m n} (t : Term nat (S m + n))
  (u : Term nat n) (du : NCert) {struct d} : option NCert :=
  match d with
  | NAtomic a => option_map forget_atomic (subA_with ap a t u du)
  | NLambda da db =>
      match t with
      | lam A b =>
          match subN_with ap da A u du, @subN_with ap db (S m) n b u du with
          | Some da', Some db' => Some (NLambda da' db')
          | _, _ => None
          end
      | _ => None
      end
  | NExpand w dn =>
      match witness_target t w with
      | Some next =>
          match subW_with ap w t u du, subN_with ap dn next u du with
          | Some w', Some dn' => Some (NExpand w' dn')
          | _, _ => None
          end
      | None => None
      end
  end
with subA_with (ap : AppWorker) (d : ACert) {m n} (t : Term nat (S m + n))
  (u : Term nat n) (du : NCert) {struct d} : option atomic_or_normal :=
  match d with
  | ASort => match t with 𝓤 _ => Some (inl ASort) | _ => None end
  | AVar =>
      match t with
      | var i => match cut_variable m n i with
                 | Some _ => Some (inl AVar) | None => Some (inr du) end
      | _ => None
      end
  | AProduct da db =>
      match t with
      | Π A B =>
          match subN_with ap da A u du, @subN_with ap db (S m) n B u du with
          | Some da', Some db' => Some (inl (AProduct da' db'))
          | _, _ => None
          end
      | _ => None
      end
  | AApplication df dx =>
      match t with
      | app f x =>
          match subA_with ap df f u du, subN_with ap dx x u du with
          | Some (inl df'), Some dx' => Some (inl (AApplication df' dx'))
          | Some (inr q), Some dx' =>
              option_map (@inr ACert NCert) (ap (m + n) q (f ◁ᵢ u) (x ◁ᵢ u) dx')
          | _, _ => None
          end
      | _ => None
      end
  end
with subW_with (ap : AppWorker) (d : WCert) {m n} (t : Term nat (S m + n))
  (u : Term nat n) (du : NCert) {struct d} : option WCert :=
  match d with
  | WBeta da dx =>
      match t with
      | app (lam A b) x =>
          match subN_with ap da A u du, subN_with ap dx x u du with
          | Some da', Some dx' => Some (WBeta da' dx')
          | _, _ => None
          end
      | _ => None
      end
  | WFunction w =>
      match t with
      | app f x => option_map WFunction (subW_with ap w f u du)
      | _ => None
      end
  end.

Definition sub_worker (ap : AppWorker) : SubWorker :=
  fun m n d t u du => @subN_with ap d m n t u du.

Fixpoint app_with (sb : SubWorker) (df : NCert) {n}
  (f u : Term nat n) (du : NCert) {struct df} : option NCert :=
  match df with
  | NAtomic a => Some (NAtomic (AApplication a du))
  | NLambda da db =>
      match f with
      | lam A b => option_map (fun q => NExpand (WBeta da du) q)
          (sb 0 n db b u du)
      | _ => None
      end
  | NExpand w q =>
      match witness_target f w with
      | Some g => option_map (fun d => NExpand (WFunction w) d)
          (app_with sb q g u du)
      | None => None
      end
  end.

Definition app_worker (sb : SubWorker) : AppWorker :=
  fun n d f u du => @app_with sb d n f u du.
Definition reject_app : AppWorker := fun _ _ _ _ _ => None.

Fixpoint workers (r : nat) : (AppWorker * SubWorker)%type :=
  match r with
  | 0 => (reject_app, sub_worker reject_app)
  | S k => let ap := app_worker (snd (workers k)) in (ap, sub_worker ap)
  end.
Definition apply_at r : AppWorker := fst (workers r).
Definition substitute_at r : SubWorker := snd (workers r).

Definition ApplicationCorrect r (ap : AppWorker) : Prop :=
  forall n (G : Ctx nat n) f u A B df du s,
  s <= r -> wf G -> G ⊢ f ⇐ Π A B -> G ⊢ u ⇐ A -> G ⊢ Π A B ⇐ 𝓤 s ->
  checkN f df = true -> checkN u du = true ->
  exists d, ap n df f u du = Some d /\ checkN (app f u) d = true.

Definition NormalSpec r (sb : SubWorker) (d : NCert) : Prop :=
  forall m n (t : Term nat (S m + n)) (G : Ctx nat (S m + n)) T
    (u : Term nat n) du a,
  a <= r -> shrink G ⊢ squeeze G ⇐ 𝓤 a -> wf G -> G ⊢ t ⇐ T ->
  shrink G ⊢ u ⇐ squeeze G -> checkN t d = true -> checkN u du = true ->
  exists d', sb m n d t u du = Some d' /\ checkN (t ◁ᵢ u) d' = true.
Definition SubstitutionCorrect r (sb : SubWorker) : Prop :=
  forall d, NormalSpec r sb d.

Definition AtomicSpec r (ap : AppWorker) (d : ACert) : Prop :=
  forall m n (t : Term nat (S m + n)) (G : Ctx nat (S m + n)) T
    (u : Term nat n) du a,
  a <= r -> shrink G ⊢ squeeze G ⇐ 𝓤 a -> wf G -> G ⊢ t ⇐ T ->
  shrink G ⊢ u ⇐ squeeze G -> checkA t d = true -> checkN u du = true ->
  exists d', subA_with ap d t u du = Some d' /\
    match d' with
    | inl q => checkA (t ◁ᵢ u) q = true
    | inr q => checkN (t ◁ᵢ u) q = true /\ exists s, s <= r /\ G ⊢ T ⇐ 𝓤 s
    end.

Definition StepSpec r (ap : AppWorker) (d : WCert) : Prop :=
  forall m n (t : Term nat (S m + n)) (G : Ctx nat (S m + n)) T
    (u : Term nat n) du a,
  a <= r -> shrink G ⊢ squeeze G ⇐ 𝓤 a -> wf G -> G ⊢ t ⇐ T ->
  shrink G ⊢ u ⇐ squeeze G -> checkW t d = true -> checkN u du = true ->
  exists d', subW_with ap d t u du = Some d' /\ checkW (t ◁ᵢ u) d' = true.

Lemma selected_classifier_grade m n (G : Ctx nat (S m + n)) T a :
  shrink G ⊢ squeeze G ⇐ 𝓤 a -> wf G ->
  G ⊢ var division ⇐ T -> G ⊢ T ⇐ 𝓤 a.
Proof.
  intros HD HG HT. pose proof HT as HC.
  apply type_is_correct in HC; auto. destruct HC as [r HR].
  assert (E : (𝓤 r : Term nat (S m + n)) =ᵝ 𝓤 a).
  { eapply type_stability with (Γ := G) (t := T)
      (t' := rename up (squeeze G)); eauto.
    - apply unshrink_lemma with (T := 𝓤 a). exact HD.
    - rewrite squeeze_prop. now apply var_inversion in HT.
  }
  apply equiv_𝓤_inversion in E. now subst r.
Qed.

Lemma application_classifier_bound r n (G : Ctx nat n) f x T A B s :
  wf G -> G ⊢ app f x ⇐ T -> G ⊢ x ⇐ A ->
  T =ᵝ subst B x -> G ⊢ Π A B ⇐ 𝓤 s -> s <= r ->
  exists b, b <= r /\ G ⊢ T ⇐ 𝓤 b.
Proof.
  intros HG HT HX HE HP HS.
  destruct (Π_inversion RankSorts A (𝓤 s) B HP)
    as [a [b [q [HR [HA [HB HQ]]]]]].
  apply equiv_𝓤_inversion in HQ.
  change (q = Nat.max (S a) b) in HR.
  exists b. split; [pose proof (Nat.le_max_r (S a) b); lia |].
  pose proof HT as HC. apply type_is_correct in HC; auto.
  destruct HC as [k HK].
  assert (E : (𝓤 k : Term nat n) =ᵝ 𝓤 b).
  { eapply type_stability with (t := T) (t' := subst B x); eauto.
    apply substitution_lemma with (U := A) (T := 𝓤 b); auto. }
  apply equiv_𝓤_inversion in E. now subst k.
Qed.

Lemma witness_target_sub_with ap w :
  forall m n (t : Term nat (S m + n)) (u : Term nat n) du w',
  subW_with ap w t u du = Some w' ->
  witness_target (t ◁ᵢ u) w' =
    option_map (fun v => v ◁ᵢ u) (witness_target t w).
Proof.
  induction w as [da dx | w IH]; intros m n t u du w' H;
    destruct t; try discriminate.
  - destruct t1; try discriminate.
    cbn [subW_with] in H.
    destruct (subN_with ap da t1_1 u du) eqn:EA; try discriminate.
    destruct (subN_with ap dx t2 u du) eqn:EX; try discriminate.
    inversion H; subst. cbn [witness_target option_map].
    unfold subst_at. now rewrite replace_subst.
  - cbn [subW_with] in H.
    destruct (subW_with ap w t1 u du) eqn:EW; try discriminate.
    inversion H; subst. cbn [witness_target].
    change (option_map (fun g => app g (t2 ◁ᵢ u))
      (witness_target (t1 ◁ᵢ u) w0) =
      option_map (fun v : Term nat (S m + n) => v ◁ᵢ u)
        (option_map (fun g => app g t2) (witness_target t1 w))).
    rewrite (IH m n t1 u du w0 EW).
    destruct (witness_target t1 w); reflexivity.
Qed.

Theorem substitution_with_correct bound ap :
  ApplicationCorrect bound ap ->
  (forall d, NormalSpec bound (sub_worker ap) d) /\
  (forall d, AtomicSpec bound ap d) /\
  (forall d, StepSpec bound ap d).
Proof.
  intro HAP.
  apply certificates_induction;
    unfold NormalSpec, AtomicSpec, StepSpec, sub_worker.
  - intros a IH m n t G T u du j Hle HD HG HT HU HC HUC.
    destruct (IH m n t G T u du j Hle HD HG HT HU HC HUC)
      as [[a' | d'] [E HC']].
    + exists (NAtomic a'). split; [cbn [subN_with]; now rewrite E | exact HC'].
    + exists d'. split; [cbn [subN_with]; now rewrite E | exact (proj1 HC')].
  - intros da IHA db IHB m n t G T u du j Hle HD HG HT HU HC HUC.
    destruct t; try discriminate.
    apply andb_true_iff in HC as [HCA HCB].
    destruct (λ_inversion RankSorts t1 T t2 HT) as [r [B [HA [HB HE]]]].
    destruct (IHA m n t1 G (𝓤 r) u du j Hle HD HG HA HU HCA HUC)
      as [da' [EA HCA']].
    destruct (IHB (S m) n t2 (G & t1) B u du j Hle HD
      (@wf_cons nat RankSorts _ G t1 r HG HA) HB HU HCB HUC) as [db' [EB HCB']].
    exists (NLambda da' db'). split.
    + cbn [subN_with]. now rewrite EA, EB.
    + change (checkN (t1 ◁ᵢ u) da' && checkN (t2 ◁ᵢ u) db' = true).
      now rewrite HCA', HCB'.
  - intros w IHW dn IHN m n t G T u du j Hle HD HG HT HU HC HUC.
    cbn [checkN] in HC.
    destruct (witness_target t w) as [next |] eqn:ET; try discriminate.
    apply andb_true_iff in HC as [HCW HCN].
    destruct (checkW_sound w _ t HCW) as [next' [ET' HW]].
    rewrite ET in ET'. inversion ET'; subst next'.
    assert (HN : G ⊢ next ⇐ T).
    { eapply subject_reduction; [exact HT | exact HG |].
      now apply reduction_weakening. }
    destruct (IHW m n t G T u du j Hle HD HG HT HU HCW HUC) as [w' [EW HCW']].
    destruct (IHN m n next G T u du j Hle HD HG HN HU HCN HUC) as [dn' [EN HCN']].
    exists (NExpand w' dn'). split.
    + cbn [subN_with]. now rewrite ET, EW, EN.
    + cbn [checkN]. rewrite (witness_target_sub_with ap w m n t u du w' EW), ET.
      cbn [option_map]. now rewrite HCW', HCN'.
  - intros m n t G T u du j Hle HD HG HT HU HC HUC.
    destruct t; try discriminate. exists (inl ASort). split; reflexivity.
  - intros m n t G T u du j Hle HD HG HT HU HC HUC.
    destruct t; try discriminate.
    destruct (cut_variable m n f) as [i |] eqn:EV.
    + exists (inl AVar). split; [cbn [subA_with]; now rewrite EV |].
      rewrite (cut_variable_unselected m n f i u EV). reflexivity.
    + apply cut_variable_selected in EV. subst f.
      exists (inr du). split.
      * cbn [subA_with].
        assert (cut_variable m n (@division m n) = None) as E.
        { clear. induction m; simpl; auto. now rewrite IHm. }
        now rewrite E.
      * split.
        -- rewrite selected_substitution.
           rewrite (proj1 checks_rename du n (m + n) up u). exact HUC.
        -- exists j. split; [exact Hle |].
           eapply selected_classifier_grade; eauto.
  - intros da IHA db IHB m n t G T u du j Hle HD HG HT HU HC HUC.
    destruct t; try discriminate.
    apply andb_true_iff in HC as [HCA HCB].
    destruct (Π_inversion RankSorts t1 T t2 HT)
      as [a [b [r [HR [HA [HB HE]]]]]].
    destruct (IHA m n t1 G (𝓤 a) u du j Hle HD HG HA HU HCA HUC)
      as [da' [EA HCA']].
    destruct (IHB (S m) n t2 (G & t1) (𝓤 b) u du j Hle HD
      (@wf_cons nat RankSorts _ G t1 a HG HA) HB HU HCB HUC) as [db' [EB HCB']].
    exists (inl (AProduct da' db')). split.
    + cbn [subA_with]. now rewrite EA, EB.
    + change (checkN (t1 ◁ᵢ u) da' && checkN (t2 ◁ᵢ u) db' = true).
      now rewrite HCA', HCB'.
  - intros df IHF dx IHX m n t G T u du j Hle HD HG HT HU HC HUC.
    destruct t; try discriminate.
    apply andb_true_iff in HC as [HCF HCX].
    destruct (app_inversion RankSorts t1 t2 T HT) as [A [B [HF [HX HE]]]].
    destruct (IHF m n t1 G (Π A B) u du j Hle HD HG HF HU HCF HUC)
      as [[df' | q] [EF HCF']].
    + destruct (IHX m n t2 G A u du j Hle HD HG HX HU HCX HUC) as [dx' [EX HCX']].
      exists (inl (AApplication df' dx')). split.
      * cbn [subA_with]. now rewrite EF, EX.
      * change (checkA (t1 ◁ᵢ u) df' && checkN (t2 ◁ᵢ u) dx' = true).
        now rewrite HCF', HCX'.
    + destruct HCF' as [HCQ [s [HS HP]]].
      destruct (IHX m n t2 G A u du j Hle HD HG HX HU HCX HUC)
        as [dx' [EX HCX']].
      assert (HGS : wf (G ◁ⁱ u)).
      { apply wf_subst_at; auto. }
      assert (HFS : G ◁ⁱ u ⊢ t1 ◁ᵢ u ⇐ Π (A ◁ᵢ u) (B ◁ᵢ u)).
      { change (G ◁ⁱ u ⊢ t1 ◁ᵢ u ⇐ (Π A B) ◁ᵢ u).
        apply substitution_lemma_strong; auto. }
      assert (HXS : G ◁ⁱ u ⊢ t2 ◁ᵢ u ⇐ A ◁ᵢ u).
      { apply substitution_lemma_strong; auto. }
      assert (HPS : G ◁ⁱ u ⊢ Π (A ◁ᵢ u) (B ◁ᵢ u) ⇐ 𝓤 s).
      { change (G ◁ⁱ u ⊢ (Π A B) ◁ᵢ u ⇐ (𝓤 s) ◁ᵢ u).
        apply substitution_lemma_strong; auto. }
      destruct (HAP (m+n) (G ◁ⁱ u) (t1 ◁ᵢ u) (t2 ◁ᵢ u)
        (A ◁ᵢ u) (B ◁ᵢ u) q dx' s HS HGS HFS HXS HPS HCQ HCX')
        as [d' [ED HCD]].
      exists (inr d'). split.
      * cbn [subA_with]. now rewrite EF, EX, ED.
      * split; [exact HCD |].
        eapply application_classifier_bound; eauto.
  - intros da IHA dx IHX m n t G T u du j Hle HD HG HT HU HC HUC.
    destruct t; try discriminate. destruct t1; try discriminate.
    apply andb_true_iff in HC as [HCA HCX].
    destruct (app_inversion RankSorts (lam t1_1 t1_2) t2 T HT)
      as [A [B [HF [HX HE]]]].
    destruct (λ_inversion RankSorts t1_1 (Π A B) t1_2 HF)
      as [r [C [HA [HB HFQ]]]].
    destruct (IHA m n t1_1 G (𝓤 r) u du j Hle HD HG HA HU HCA HUC)
      as [da' [EA HCA']].
    destruct (IHX m n t2 G A u du j Hle HD HG HX HU HCX HUC) as [dx' [EX HCX']].
    exists (WBeta da' dx'). split.
    + cbn [subW_with]. now rewrite EA, EX.
    + change (checkN (t1_1 ◁ᵢ u) da' && checkN (t2 ◁ᵢ u) dx' = true).
      now rewrite HCA', HCX'.
  - intros w IH m n t G T u du j Hle HD HG HT HU HC HUC.
    destruct t; try discriminate.
    destruct (app_inversion RankSorts t1 t2 T HT) as [A [B [HF [HX HE]]]].
    destruct (IH m n t1 G (Π A B) u du j Hle HD HG HF HU HC HUC) as [w' [EW HCW']].
    exists (WFunction w'). split.
    + cbn [subW_with]. now rewrite EW.
    + exact HCW'.
Qed.

Lemma lambda_inputs_bounded k n (G : Ctx nat n) Ann body A B u s :
  s <= S k -> wf G -> G ⊢ lam Ann body ⇐ Π A B -> G ⊢ u ⇐ A ->
  G ⊢ Π A B ⇐ 𝓤 s ->
  exists a C, a <= k /\ G ⊢ Ann ⇐ 𝓤 a /\
    G & Ann ⊢ body ⇐ C /\ G ⊢ u ⇐ Ann.
Proof.
  intros HS HG HF HU HP.
  destruct (Π_inversion RankSorts A (𝓤 s) B HP)
    as [a [b [q [HR [HA [HB HQ]]]]]].
  apply equiv_𝓤_inversion in HQ.
  change (q = Nat.max (S a) b) in HR.
  assert (Hle : a <= k) by (pose proof (Nat.le_max_l (S a) b); lia).
  destruct (λ_inversion RankSorts Ann (Π A B) body HF)
    as [j [C [HAnn [HBody HE]]]].
  apply equiv_Π_inversion in HE as [EA EB].
  assert (ER : (𝓤 a : Term nat n) =ᵝ 𝓤 j).
  { eapply type_stability; eauto. }
  apply equiv_𝓤_inversion in ER. subst j.
  exists a, C. repeat split; auto.
  eapply typ_conv with (T := A) (ℓ := a); eauto.
Qed.

Theorem application_with_correct k sb :
  SubstitutionCorrect k sb -> ApplicationCorrect (S k) (app_worker sb).
Proof.
  intros HSB n G f u A B df du s HS HG HF HU HP HCF HCU.
  unfold app_worker.
  revert n G f u A B du s HS HG HF HU HP HCF HCU.
  induction df as [a | da IHA db IHB | w q IH];
    intros n G f u A B du s HS HG HF HU HP HCF HCU.
  - exists (NAtomic (AApplication a du)). split; [reflexivity |].
    cbn [checkN] in HCF.
    change (checkA f a && checkN u du = true). now rewrite HCF, HCU.
  - destruct f; try discriminate.
    apply andb_true_iff in HCF as [HCA HCB].
    destruct (lambda_inputs_bounded k n G f1 f2 A B u s HS HG HF HU HP)
      as [a [C [Hle [HAnn [HBody HUAnn]]]]].
    destruct (HSB db 0 n f2 (G & f1) C u du a Hle HAnn
      (@wf_cons nat RankSorts _ G f1 a HG HAnn) HBody HUAnn HCB HCU)
      as [q [EQ HCQ]].
    exists (NExpand (WBeta da du) q). split.
    + cbn [app_with]. now rewrite EQ.
    + change (checkN f1 da && checkN u du && checkN (subst f2 u) q = true).
      apply andb_true_iff. split; [apply andb_true_iff; auto | exact HCQ].
  - cbn [checkN] in HCF.
    destruct (witness_target f w) as [g |] eqn:ET; try discriminate.
    apply andb_true_iff in HCF as [HCW HCQ].
    destruct (checkW_sound w n f HCW) as [g' [ET' HW]].
    rewrite ET in ET'. inversion ET'; subst g'.
    assert (HF' : G ⊢ g ⇐ Π A B).
    { eapply subject_reduction; [exact HF | exact HG |].
      now apply reduction_weakening. }
    destruct (IH n G g u A B du s HS HG HF' HU HP HCQ HCU) as [d [ED HCD]].
    exists (NExpand (WFunction w) d). split.
    + cbn [app_with]. now rewrite ET, ED.
    + cbn [checkN witness_target]. rewrite ET.
      cbn [option_map checkW]. now rewrite HCW, HCD.
Qed.

Lemma reject_application_correct : ApplicationCorrect 0 reject_app.
Proof.
  intros n G f u A B df du s HS HG HF HU HP HCF HCU.
  assert (s = 0) by lia. subst s.
  exfalso. exact (product_not_grade_zero n G A B HP).
Qed.

Theorem workers_correct r :
  ApplicationCorrect r (fst (workers r)) /\
  SubstitutionCorrect r (snd (workers r)).
Proof.
  induction r as [|r [HA HS]].
  - change (ApplicationCorrect 0 reject_app /\
      SubstitutionCorrect 0 (sub_worker reject_app)).
    split; [exact reject_application_correct |].
    exact (proj1 (substitution_with_correct 0 reject_app reject_application_correct)).
  - change (ApplicationCorrect (S r) (app_worker (snd (workers r))) /\
      SubstitutionCorrect (S r) (sub_worker (app_worker (snd (workers r))))).
    pose proof (application_with_correct r (snd (workers r)) HS) as HC.
    split; [exact HC |].
    exact (proj1 (substitution_with_correct (S r) _ HC)).
Qed.

Corollary apply_at_succeeds r : ApplicationCorrect r (apply_at r).
Proof. exact (proj1 (workers_correct r)). Qed.

Corollary substitute_at_succeeds r : SubstitutionCorrect r (substitute_at r).
Proof. exact (proj2 (workers_correct r)). Qed.

End PositiveNormalizationStratified.
Print Assumptions PositiveNormalizationStratified.substitution_with_correct.
Print Assumptions PositiveNormalizationStratified.application_with_correct.
Print Assumptions PositiveNormalizationStratified.workers_correct.
Print Assumptions PositiveNormalizationStratified.apply_at_succeeds.
Print Assumptions PositiveNormalizationStratified.substitute_at_succeeds.
