(** Native origin of the two numerical labels. Each one is witnessed by the
    original annotated PTS typing relation in its actual binder context. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Inversions Preservation Ranks Reduction DefEq AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds RedexRanks Morphisms Safety.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
  PositiveNormalizationMemoryTyping PositiveNormalizationReductionProfile MatchedGradeDevelopment.

Module MatchedGradeTyping.
Import MatchedGradeDevelopment.MatchedGradeDevelopment
  PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryTyping.PositiveNormalizationMemoryTyping
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile.

Definition visible {n} (t : term n) := erase (forget t).
Definition application {n} (G : Ctx nat n) (f u : Term nat n) a b :=
  exists U V, typ G f (Π U V) /\ typ G u U /\ typ G U (𝓤 a) /\ typ (G & U) V (𝓤 b).

Fixpoint witnessed {n} (G : Ctx nat n) (t : term n) : Prop :=
  match t with
  | GSort _ | GVar _ => True
  | GPi a A B => typ G (visible A) (𝓤 a) /\ witnessed G A /\ witnessed (G & visible A) B
  | GLam a b A s => typ G (visible A) (𝓤 a) /\ TypeRank (G & visible A) (visible s) b /\
                    witnessed G A /\ witnessed (G & visible A) s
  | GApp a b f u => application G (visible f) (visible u) a b /\ witnessed G f /\ witnessed G u
  | GKeep s m => witnessed G s /\ witnessed G m
  end.

Lemma visible_ren m n (rho : Fin m -> Fin n) (t : term m) :
  visible (ren rho t) = rename rho (visible t).
Proof. unfold visible; rewrite forget_ren, erase_rename; reflexivity. Qed.
Lemma visible_repl m n (sigma : Fin m -> term n) (t : term m) :
  visible (repl sigma t) = replace (fun i => visible (sigma i)) (visible t).
Proof. unfold visible; rewrite forget_repl, erase_replace; reflexivity. Qed.
Lemma visible_lift m n (sigma : Fin m -> term n) i :
  visible (lift sigma i) = transpose (fun j => visible (sigma j)) i.
Proof. unfold visible; rewrite forget_lift, erase_transpose; reflexivity. Qed.

Lemma typed_ren_sort m n G D (rho : Fin m -> Fin n) t a :
  TypedRen G D rho -> typ G t (𝓤 a) -> typ D (rename rho t) (𝓤 a).
Proof. intros HR HT. exact (typing_rename G D rho _ _ HR HT). Qed.
Lemma ren_rank m n G D (rho : Fin m -> Fin n) t a :
  TypedRen G D rho -> TypeRank G t a -> TypeRank D (rename rho t) a.
Proof. intros HR [T [HT HA]]; exists (rename rho T); eauto using typing_rename, typed_ren_sort. Qed.
Lemma ren_application m n G D (rho : Fin m -> Fin n) f u a b :
  TypedRen G D rho -> application G f u a b ->
  application D (rename rho f) (rename rho u) a b.
Proof.
  intros HR [U [V [HF [HU [HA HB]]]]]. exists (rename rho U), (rename (weak rho) V).
  repeat split; eauto using typing_rename, typed_ren_sort, typed_ren_lift.
  exact (typing_rename G D rho _ _ HR HF).
Qed.

Lemma witnessed_ren m (t : term m) : forall n G D (rho : Fin m -> Fin n),
  TypedRen G D rho -> witnessed G t -> witnessed D (ren rho t).
Proof.
  induction t; intros k G D rho HR H; cbn [ren witnessed] in *; rewrite ?visible_ren;
    intuition eauto using typed_ren_sort, ren_application, ren_rank, typed_ren_lift.
Qed.

Lemma typed_repl_sort m n G D (sigma : Fin m -> Term nat n) t a :
  TypedSub G D sigma -> typ G t (𝓤 a) -> typ D (replace sigma t) (𝓤 a).
Proof. intros HS HT. exact (typing_replace G _ _ HT _ D sigma HS). Qed.
Lemma repl_application m n G D (sigma : Fin m -> Term nat n) f u a b :
  TypedSub G D sigma -> application G f u a b ->
  application D (replace sigma f) (replace sigma u) a b.
Proof.
  intros HR [U [V [HF [HU [HA HB]]]]]. exists (replace sigma U), (replace (transpose sigma) V).
  repeat split; eauto using typing_replace, typed_repl_sort, typed_sub_lift.
  exact (typing_replace G _ _ HF _ D sigma HR).
Qed.

Lemma sub_lift m n G D (sigma : Fin m -> term n) A :
  TypedSub G D (fun i => visible (sigma i)) ->
  TypedSub (G & A) (D & replace (fun i => visible (sigma i)) A) (fun i => visible (lift sigma i)).
Proof.
  intros HS i; rewrite visible_lift, (replace_ext _ _ (visible_lift _ _ sigma)).
  apply typed_sub_lift, HS.
Qed.

Lemma sub_lift_witnesses m n D (sigma : Fin m -> term n) A :
  (forall i, witnessed D (sigma i)) -> forall i, witnessed (D & A) (lift sigma i).
Proof.
  intros HS i; dependent elimination i; cbn [lift fin_match]; [exact I|].
  apply witnessed_ren with (G:=D); [apply typed_ren_shift|apply HS].
Qed.

Lemma witnessed_repl m (t : term m) : forall n G D (sigma : Fin m -> term n),
  TypedSub G D (fun i => visible (sigma i)) -> (forall i, witnessed D (sigma i)) ->
  witnessed G t -> witnessed D (repl sigma t).
Proof.
  induction t; intros k G D sigma HR HI H; cbn [repl witnessed] in *; rewrite ?visible_repl;
    intuition eauto using typed_repl_sort, repl_application, type_rank_replace, sub_lift, sub_lift_witnesses.
Qed.

Lemma witnessed_single n G A (s : term (S n)) u :
  typ G (visible u) A -> witnessed (G & A) s -> witnessed G u -> witnessed G (single s u).
Proof.
  intros HU HS WU. unfold single. eapply witnessed_repl; [| |exact HS].
  - intro i. assert (E : forall j, visible (fin_match u (fun i => GVar i) j) =
      fin_match (visible u) (fun i => var i) j) by (intro j; dependent elimination j; reflexivity).
    rewrite E, (replace_ext _ _ E). apply typed_sub_single, HU.
  - intro i; dependent elimination i; [exact WU|exact I].
Qed.

Lemma ren_id_ext m (t : term m) : forall (rho : Fin m -> Fin m),
  (forall i, rho i = i) -> ren rho t = t.
Proof.
  induction t; intros rho H; cbn [ren]; f_equal; auto;
    apply IHt2; intro i; dependent elimination i; cbn [weak fin_match]; try reflexivity; now rewrite H.
Qed.

Lemma witnessed_binder_reduction n G (A A' : Term nat n) a (s : term (S n)) :
  wf G -> typ G A (𝓤 a) -> reduces_to nat n A A' ->
  witnessed (G & A) s -> witnessed (G & A') s.
Proof.
  intros HG HA HR H. rewrite <- (ren_id_ext _ s (fun i => i) (fun _ => eq_refl)).
  eapply witnessed_ren; [eapply typed_ren_context_last; eassumption|exact H].
Qed.

(** At an actual beta head, original product injectivity determines the
    domain. The rank of the result is the rank of the substituted body. *)
Lemma beta_labels n G (A : Term nat n) (s : Term nat (S n)) u a b c d :
  wf G -> application G (lam A s) u a b ->
  typ G A (𝓤 c) -> TypeRank (G & A) s d -> a=c /\ b=d /\ typ G u A.
Proof.
  intros HG [U [V [HF [HU [HA HB]]]]] HC HD.
  destruct (λ_inversion RankSorts A (Π U V) s HF) as [i [C [HAnn [HBody E]]]].
  apply equiv_Π_inversion in E as [EU EV].
  assert (HU' : typ G u A) by (eapply typ_conv; eassumption).
  split; [eapply convertible_sort_rank; eassumption|]; split; [|exact HU'].
  eapply type_rank_unique with (t:=subst s u); [exact HG| |eapply type_rank_substitution; eassumption].
  eapply type_rank_reduction with (t:=app (lam A s) u); [exact HG| |apply rtc_in; constructor].
  exists (subst V u); split; [eapply typ_app; eassumption|].
  change (typ G (subst V u) (subst (𝓤 b) u)); eapply substitution_lemma; eassumption.
Qed.

Lemma same_refl a b : same a b a b = true.
Proof. unfold same; rewrite !Nat.eqb_refl; reflexivity. Qed.

Lemma witnessed_compatible n (f : term n) : forall G a b u,
  wf G -> application G (visible f) u a b -> witnessed G f -> compatible a b f.
Proof.
  induction f as [n r|n i|n c A IHA B IHB|n c d A IHA s IHs|
                  n c d h IHh v IHv|n h IHh m IHm]; intros G a b u HG P H; try exact I.
  - destruct H as [HA [HB HW]]. destruct (beta_labels _ _ _ _ _ _ _ _ _ HG P HA HB) as [-> [-> _]].
    apply same_refl.
  - destruct H as [H M]; eapply IHh; eassumption.
Qed.

Lemma witnessed_aligned n (t : term n) : forall G, wf G -> witnessed G t -> aligned t.
Proof.
  induction t; intros G HG H; cbn [witnessed aligned] in *; intuition eauto using wf_cons, witnessed_compatible.
Qed.

Lemma witnessed_apply n (f : term n) : forall G a b u,
  wf G -> application G (visible f) (visible u) a b -> witnessed G f -> witnessed G u ->
  witnessed G (apply_head a b f u) /\ forget (apply_head a b f u) = memory_apply (forget f) (forget u).
Proof.
  induction f as [n r|n i|n c A IHA B IHB|n c d A IHA s IHs|
                  n c d h IHh v IHv|n h IHh m IHm]; intros G a b u HG P F U;
    cbn [apply_head forget memory_apply]; try solve [split; [exact (conj P (conj F U))|reflexivity]].
  - destruct F as [HA [HB [WA WS]]].
    destruct (beta_labels _ _ _ _ _ _ _ _ _ HG P HA HB) as [-> [-> HU]].
    rewrite same_refl; cbn [witnessed forget]; rewrite forget_single.
    split; [|reflexivity]. repeat split; try assumption.
    eapply witnessed_single; eassumption.
  - destruct F as [WH WM], (IHh _ _ _ _ HG P WH U) as [HR E].
    cbn [witnessed forget]; rewrite E; auto.
Qed.

Lemma round_visible n (t : term n) :
  forget (develop t) = memory_pass (forget t) -> visible (develop t) = greedy (visible t).
Proof. unfold visible; intro E; rewrite E, erase_pass; reflexivity. Qed.

Lemma round_preserves n (t : term n) G T :
  wf G -> typ G (visible t) T -> forget (develop t) = memory_pass (forget t) ->
  typ G (visible (develop t)) T.
Proof. intros HG HT H; rewrite (round_visible _ _ H); eapply subject_reduction'; eauto using greedy_sound. Qed.

Lemma round_binder_rank n (A : term n) (s : term (S n)) G a b :
  wf G -> typ G (visible A) (𝓤 a) -> TypeRank (G & visible A) (visible s) b ->
  forget (develop A) = memory_pass (forget A) -> forget (develop s) = memory_pass (forget s) ->
  TypeRank (G & visible (develop A)) (visible (develop s)) b.
Proof.
  intros HG HA HR EA ES; rewrite (round_visible _ _ EA), (round_visible _ _ ES).
  pose proof (type_rank_greedy (G & visible A) (visible s) b (wf_cons a HG HA) HR) as H.
  pose proof (ren_rank _ _ _ _ (fun i=>i) _ _ (typed_ren_context_last G (visible A) _ a HG HA
    (greedy_sound _)) H) as K. now rewrite rename_id in K.
Qed.

Theorem witnessed_develop n (t : term n) : forall G, wf G -> witnessed G t ->
  witnessed G (develop t) /\ forget (develop t) = memory_pass (forget t).
Proof.
  induction t as [n r|n i|n a A IHA B IHB|n a b A IHA s IHs|
                  n a b f IHf u IHu|n s IHs m IHm];
    intros G HG H; cbn [develop witnessed forget memory_pass] in *; try solve [auto].
  - destruct H as [HA [WA WB]]. destruct (IHA _ HG WA) as [WA' EA].
    destruct (IHB _ (wf_cons a HG HA) WB) as [WB' EB].
    split; [|congruence]. split; [eapply round_preserves; eassumption|].
    split; [exact WA'|]. eapply witnessed_binder_reduction; [exact HG|exact HA| |exact WB'].
    rewrite (round_visible _ _ EA); apply greedy_sound.
  - destruct H as [HA [RB [WA WS]]]. destruct (IHA _ HG WA) as [WA' EA].
    destruct (IHs _ (wf_cons a HG HA) WS) as [WS' ES].
    split; [|congruence]. split; [eapply round_preserves; eassumption|].
    split; [eapply round_binder_rank; eassumption|].
    split; [exact WA'|]. eapply witnessed_binder_reduction; [exact HG|exact HA| |exact WS'].
    rewrite (round_visible _ _ EA); apply greedy_sound.
  - destruct H as [[U [V [HF [HU [HA HB]]]]] [WF WU]].
    destruct (IHf _ HG WF) as [WF' EF], (IHu _ HG WU) as [WU' EU].
    rewrite <- EF, <- EU. apply witnessed_apply; try assumption.
    exists U,V; repeat split; eauto using round_preserves.
  - destruct H as [WS WM], (IHs _ HG WS) as [WS' ES], (IHm _ HG WM) as [WM' EM].
    split; [auto|congruence].
Qed.

Theorem witnessed_endpoint n G k (t : term n) :
  wf G -> witnessed G t -> aligned (rounds k t).
Proof.
  intros HG; revert t; induction k; intros t W; cbn [rounds].
  - eapply witnessed_aligned; eassumption.
  - apply IHk; exact (proj1 (witnessed_develop _ _ _ HG W)).
Qed.

Definition context_grades {n} (G : Ctx nat n) (rho : Fin n -> nat) :=
  forall i, typ G (G !! i) (𝓤 (rho i)).

Lemma extend_grades n (G : Ctx nat n) rho A a :
  context_grades G rho -> typ G A (𝓤 a) -> context_grades (G & A) (extend rho a).
Proof.
  intros H HA i; dependent elimination i as [fzero|fsucc i];
    cbn [index ctx_top ctx_pred extend fin_match].
  - exact (weakening _ _ _ _ HA).
  - exact (weakening _ _ _ _ (H i)).
Qed.

Lemma visible_matches n (t : term n) : forall a b,
  matches a b t = true -> isLambda (visible t) = true.
Proof. induction t; intros; try reflexivity; try discriminate; eauto. Qed.

Lemma sort_zero n (G : Ctx nat n) i : TypeRank G (𝓤 i) 0.
Proof. exists (𝓤 0); split; constructor; reflexivity. Qed.

Lemma type_zero n (G : Ctx nat n) t i : typ G t (𝓤 i) -> TypeRank G t 0.
Proof. intro H; exists (𝓤 i); split; [exact H|constructor; reflexivity]. Qed.

Definition decorates {n} (G : Ctx nat n) rho d (M : memory n) (t : term n) :=
  forget t=M /\ witnessed G t /\ valid rho t /\ bounded d t /\ TypeRank G (erase M) (grade rho t).

Theorem decorate n (M : memory n) : forall (G : Ctx nat n) rho T d,
  wf G -> typ G (erase M) T -> context_grades G rho -> MemorySafe G M d ->
  exists t, decorates G rho d M t.
Proof.
  induction M as [n r|n A IHA B IHB|n i|n A IHA s IHs|n f IHf u IHu|n s IHs m IHm];
    intros G rho T k HG HT E [RS GS]; cbn [erase RankSafe GarbageSafe] in *.
  - exists (GSort r); repeat split; try exact I; apply sort_zero.
  - destruct (Π_inversion RankSorts _ _ _ HT) as [a [b [r [HR [HA [HB Eq]]]]]].
    destruct RS as [SA SB], GS as [ZA ZB].
    destruct (IHA _ _ _ _ HG HA E (conj SA ZA)) as [A' [EA [WA [VA [BA RA]]]]].
    destruct (IHB _ _ _ _ (wf_cons a HG HA) HB (extend_grades _ _ _ _ _ E HA)
      (conj SB ZB)) as [B' [EB [WB [VB [BB RB]]]]].
    exists (GPi a A' B'); unfold decorates; cbn [forget witnessed valid bounded grade erase].
    unfold visible in *; rewrite EA, EB; repeat split; try assumption.
    eapply type_zero, typ_Π; eassumption.
  - exists (GVar i); repeat split; try exact I. exists (G !! i); split; [constructor|apply E].
  - destruct (λ_inversion RankSorts _ _ _ HT) as [a [B [HA [HB Eq]]]].
    pose (HW:=wf_cons a HG HA). destruct (type_is_correct _ _ HB HW) as [b HBs].
    destruct RS as [SA SS], GS as [ZA ZS].
    destruct (IHA _ _ _ _ HG HA E (conj SA ZA)) as [A' [EA [WA [VA [BA RA]]]]].
    destruct (IHs _ _ _ _ HW HB (extend_grades _ _ _ _ _ E HA) (conj SS ZS))
      as [s' [ES [WS [VS [BS RS]]]]].
    assert (RB : TypeRank (G & erase A) (erase s) b) by (exists B; auto).
    assert (EG : grade (extend rho a) s'=b) by (eapply type_rank_unique; eassumption).
    exists (GLam a b A' s'); unfold decorates; cbn [forget witnessed valid bounded grade erase].
    unfold visible in *; rewrite EA, ES; repeat split; try assumption.
    exists (Π (erase A) B); split; [eapply typ_λ; eassumption|eapply typ_Π; try eassumption; reflexivity].
  - destruct (app_inversion RankSorts _ _ _ HT) as [U [V [HF [HU Eq]]]].
    destruct (type_is_correct _ _ HF HG) as [r HP].
    destruct (product_rank_components _ _ _ _ HP) as [a [b [HA [HB [ER [_ _]]]]]].
    destruct RS as [SF [SU Root]], GS as [ZF ZU].
    destruct (IHf _ _ _ _ HG HF E (conj SF ZF)) as [f' [EF [WF [VF [BF RF]]]]].
    destruct (IHu _ _ _ _ HG HU E (conj SU ZU)) as [u' [EU [WU [VU [BU RU]]]]].
    assert (RFn : TypeRank G (erase f) (product_grade a b)) by (exists (Π U V); subst r; auto).
    assert (RUn : TypeRank G (erase u) a) by (exists U; auto).
    assert (EqF : grade rho f'=product_grade a b) by (eapply type_rank_unique; eassumption).
    assert (EqU : grade rho u'=a) by (eapply type_rank_unique; eassumption).
    exists (GApp a b f' u'); unfold decorates; cbn [forget witnessed valid bounded grade erase].
    unfold visible in *; rewrite EF, EU; repeat split; try assumption.
    + exists U,V; auto.
    + intro HH; apply Root; [|exact RFn]. pose proof (visible_matches _ _ _ _ HH) as HL.
      unfold visible in HL; now rewrite EF in HL.
    + exists (subst V (erase u)); split; [eapply typ_app; eassumption|].
      change (typ G (subst V (erase u)) (subst (𝓤 b) (erase u))); eapply substitution_lemma; eassumption.
  - destruct GS as [ZS [ZM [U [HU SU]]]].
    destruct (IHs _ _ _ _ HG HT E (conj RS ZS)) as [s' [ES [WS [VS [BS RR]]]]].
    destruct (IHm _ _ _ _ HG HU E (conj SU ZM)) as [m' [EM [WM [VM [BM RM]]]]].
    exists (GKeep s' m'); unfold decorates; cbn [forget witnessed valid bounded grade erase].
    rewrite ES, EM; repeat split; assumption.
Qed.

Corollary closed_typed_endpoint k (M : memory 0) T :
  typ ε (erase M) T -> MemorySafe ε M k ->
  exists t, forget t=M /\ valid (fun _ : Fin 0 => 0) t /\
    bounded k t /\ aligned (rounds k t).
Proof.
  intros HT HS; pose (rho:=(fun _ : Fin 0 => 0)).
  assert (E : context_grades ε rho) by (intro i; inversion i).
  destruct (decorate _ M _ _ _ _ wf_empty HT E HS) as [t [EQ [W [V [B R]]]]].
  exists t; repeat split; try assumption. eapply witnessed_endpoint; [constructor|exact W].
Qed.

Theorem closed_typed_profile k (M : memory 0) T :
  typ ε (erase M) T -> MemorySafe ε M k ->
  let cap := tower (S k) (2*memory_nodes M+2) in Profile (erase M) cap cap.
Proof.
  intros HT HS. destruct (closed_typed_endpoint _ _ _ HT HS) as [t [<- [V [B A]]]].
  exact (endpoint_profile _ _ _ _ V B A).
Qed.

End MatchedGradeTyping.
Print Assumptions MatchedGradeTyping.beta_labels.
Print Assumptions MatchedGradeTyping.witnessed_develop.
Print Assumptions MatchedGradeTyping.decorate.
Print Assumptions MatchedGradeTyping.closed_typed_endpoint.
Print Assumptions MatchedGradeTyping.closed_typed_profile.
