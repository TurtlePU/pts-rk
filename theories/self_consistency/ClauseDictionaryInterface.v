(** Exact rank-four clause dictionary interface. The Church list is the
    literal shared List4 encoding used by RepresentedCheckerClauses.
    Membership and Fill contain no interpretation or branch package;
    All remains a separate explicit argument. A clause guard certifies an
    actual list entry, not merely membership of its endpoints in support.
    No canonicity, eta conversion, or cumulative embedding is assumed. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq Reduction AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import InternalCarrier InternalFiniteDictionaries
  RepresentedCheckerClauses NamedBeta NamedTemplates.
Import ListNotations.

Module ClauseDictionaryInterface.
Import CommonCodes Core Structural.
Module RC := RepresentedCheckerClauses.RepresentedCheckerClauses.
Module FD := InternalFiniteDictionaries.InternalFiniteDictionaries.
Module NB := NamedBeta.NamedBeta.
Module NT := NamedTemplates.NamedTemplates.

Definition List E := RC.List 4 E.
Definition Nil E := RC.Nil 4 E.
Definition Cons E x L := RC.Cons 4 E x L.
Theorem list_at_sorted {n} (G : Ctx nat n) E : Typed G E (𝓤 4) ->
  Typed G (RC.list_at 4 E) (𝓤 6).
Proof. apply RC.list_at_sorted; auto. Qed.
Definition motive E := nArrow E (NSort 2).
Definition telescope := close
  (nlams [(0, NSort 4); (1, List (NVar 0)); (3, motive (NVar 0)); (4, NSort 3)]
    (napps (NVar 1) [NSort 3;
      nlams [(10, NVar 0); (11, NSort 3)]
        (nArrow (NApp (NVar 3) (NVar 10)) (NVar 11)); NVar 4])) eq_refl.
Definition Tel E L P R := napps (NClosed telescope) [E; L; P; R].
Definition telescope_type := close
  (npis [(0, NSort 4); (1, List (NVar 0)); (3, motive (NVar 0)); (4, NSort 3)]
    (NSort 3)) eq_refl.
Theorem telescope_typed : Typed ε telescope telescope_type.
Proof. RkCheck.certify_with 1024. Qed.

Definition all := close
  (nlams [(0, NSort 4); (1, List (NVar 0)); (3, motive (NVar 0))]
    (NPi 4 (NSort 3) (nArrow (Tel (NVar 0) (NVar 1) (NVar 3) (NVar 4))
      (NVar 4)))) eq_refl.
Definition All E L P := napps (NClosed all) [E; L; P].
Definition all_type := close
  (npis [(0, NSort 4); (1, List (NVar 0)); (3, motive (NVar 0))]
    (NSort 4)) eq_refl.
Theorem all_sorted : Typed ε all all_type.
Proof. RkCheck.certify_with 1024. Qed.

Definition guard := close
  (nlams [(0, NSort 4); (1, List (NVar 0)); (2, NVar 0)]
    (NPi 3 (motive (NVar 0))
      (Tel (NVar 0) (NVar 1) (NVar 3)
        (nArrow (NClosed FD.padding) (NApp (NVar 3) (NVar 2)))))) eq_refl.
Definition Guard E L x := napps (NClosed guard) [E; L; x].
Definition guard_type := close
  (npis [(0, NSort 4); (1, List (NVar 0)); (2, NVar 0)] (NSort 6)) eq_refl.
Theorem guard_sorted : Typed ε guard guard_type.
Proof. RkCheck.certify_with 1024. Qed.

Definition fill := close
  (nlams [(0, NSort 4); (1, List (NVar 0))]
    (npis [(3, motive (NVar 0)); (4, NSort 3)]
      (nArrow (NVar 4) (Tel (NVar 0) (NVar 1) (NVar 3) (NVar 4))))) eq_refl.
Definition Fill E L := napps (NClosed fill) [E; L].
Definition fill_type := close
  (npis [(0, NSort 4); (1, List (NVar 0))] (NSort 6)) eq_refl.
Theorem fill_sorted : Typed ε fill fill_type.
Proof. RkCheck.certify_with 1024. Qed.

Definition all_nil_type := close
  (npis [(0, NSort 4); (3, motive (NVar 0))]
    (All (NVar 0) (Nil (NVar 0)) (NVar 3))) eq_refl.
Definition all_nil := close
  (nlams [(0, NSort 4); (3, motive (NVar 0)); (4, NSort 3); (5, NVar 4)]
    (NVar 5)) eq_refl.
Theorem all_nil_typed : Typed ε all_nil all_nil_type.
Proof. RkCheck.certify_with 1024. Qed.

Definition all_cons_fields := [(0, NSort 4); (2, NVar 0); (1, List (NVar 0));
  (3, motive (NVar 0)); (5, NApp (NVar 3) (NVar 2));
  (6, All (NVar 0) (NVar 1) (NVar 3))].
Definition all_cons_type := close (npis all_cons_fields
  (All (NVar 0) (Cons (NVar 0) (NVar 2) (NVar 1)) (NVar 3))) eq_refl.
Definition all_cons := close
  (nlams (all_cons_fields ++ [(4, NSort 3);
    (7, Tel (NVar 0) (Cons (NVar 0) (NVar 2) (NVar 1)) (NVar 3) (NVar 4))])
    (napps (NVar 6) [NVar 4; NApp (NVar 7) (NVar 5)])) eq_refl.
Theorem all_cons_typed : Typed ε all_cons all_cons_type.
Proof. RkCheck.certify_with 2048. Qed.

Definition fill_nil_type := close
  (NPi 0 (NSort 4) (Fill (NVar 0) (Nil (NVar 0)))) eq_refl.
Definition fill_nil := close
  (nlams [(0, NSort 4); (3, motive (NVar 0)); (4, NSort 3); (5, NVar 4)]
    (NVar 5)) eq_refl.
Theorem fill_nil_typed : Typed ε fill_nil fill_nil_type.
Proof. RkCheck.certify_with 1024. Qed.
Definition fill_cons_fields := [(0, NSort 4); (2, NVar 0); (1, List (NVar 0));
  (6, Fill (NVar 0) (NVar 1))].
Definition fill_cons_type := close (npis fill_cons_fields
  (Fill (NVar 0) (Cons (NVar 0) (NVar 2) (NVar 1)))) eq_refl.
Definition fill_cons := close
  (nlams (fill_cons_fields ++ [(3, motive (NVar 0)); (4, NSort 3);
    (5, NVar 4); (7, NApp (NVar 3) (NVar 2))])
    (napps (NVar 6) [NVar 3; NVar 4; NVar 5])) eq_refl.
Theorem fill_cons_typed : Typed ε fill_cons fill_cons_type.
Proof. RkCheck.certify_with 2048. Qed.

Definition guard_head_fields := [(0, NSort 4); (2, NVar 0); (1, List (NVar 0));
  (6, Fill (NVar 0) (NVar 1))].
Definition guard_head_type := close (npis guard_head_fields
  (Guard (NVar 0) (Cons (NVar 0) (NVar 2) (NVar 1)) (NVar 2))) eq_refl.
Definition guard_head := close
  (nlams (guard_head_fields ++ [(3, motive (NVar 0)); (5, NApp (NVar 3) (NVar 2))])
    (napps (NVar 6) [NVar 3; nArrow (NClosed FD.padding) (NApp (NVar 3) (NVar 2));
      NLam 7 (NClosed FD.padding) (NVar 5)])) eq_refl.
Theorem guard_head_typed : Typed ε guard_head guard_head_type.
Proof. RkCheck.certify_with 2048. Qed.
Definition guard_tail_fields := [(0, NSort 4); (8, NVar 0); (1, List (NVar 0));
  (2, NVar 0); (6, Guard (NVar 0) (NVar 1) (NVar 2))].
Definition guard_tail_type := close (npis guard_tail_fields
  (Guard (NVar 0) (Cons (NVar 0) (NVar 8) (NVar 1)) (NVar 2))) eq_refl.
Definition guard_tail := close
  (nlams (guard_tail_fields ++ [(3, motive (NVar 0)); (5, NApp (NVar 3) (NVar 8))])
    (NApp (NVar 6) (NVar 3))) eq_refl.
Theorem guard_tail_typed : Typed ε guard_tail guard_tail_type.
Proof. RkCheck.certify_with 2048. Qed.

Definition eliminate_fields := [(0, NSort 4); (1, List (NVar 0)); (2, NVar 0);
  (6, Guard (NVar 0) (NVar 1) (NVar 2)); (3, motive (NVar 0));
  (5, All (NVar 0) (NVar 1) (NVar 3))].
Definition eliminate_type := close
  (npis eliminate_fields (NApp (NVar 3) (NVar 2))) eq_refl.
Definition eliminate := close (nlams eliminate_fields
  (napps (NVar 5) [nArrow (NClosed FD.padding) (NApp (NVar 3) (NVar 2));
    NApp (NVar 6) (NVar 3); NClosed FD.padding_witness])) eq_refl.
Theorem eliminate_type_sorted : Typed ε eliminate_type (𝓤 7).
Proof. RkCheck.certify_with 2048. Qed.
Theorem eliminate_typed : Typed ε eliminate eliminate_type.
Proof. RkCheck.certify_with 2048. Qed.

(** Application in arbitrary original contexts, not just closed quotations. *)
Theorem eliminate_application {n} (G : Ctx nat n) e xs final result :
  NB.NamedSpine G eliminate_fields e xs final ->
  NT.evaluate (NApp (NVar 3) (NVar 2)) final = Some result ->
  Typed G (NB.apply_spine (lift_closed eliminate) xs) result.
Proof.
  intros Hs Hr; eapply (NB.named_spine_application G eliminate_fields
    e xs final (NApp (NVar 3) (NVar 2))); [exact Hs| |exact Hr|].
  - exact (NT.evaluate_close (npis eliminate_fields (NApp (NVar 3) (NVar 2))) eq_refl n e).
  - apply lift_closed_typed, eliminate_typed.
Qed.

(** The concrete eliminator and list operations compute by forward beta
    reduction on arbitrary open arguments, without an eta principle. *)
Theorem eliminate_beta {n} (E L x g P a : Term nat n) :
  reduces_to nat n (NB.apply_spine (lift_closed eliminate) [E;L;x;g;P;a])
    (NB.apply_spine a [Arrow (lift_closed FD.padding) (app P x);
      app g P; lift_closed FD.padding_witness]).
Proof. unfold eliminate; eapply RC.closed_spine_reduce; [repeat constructor|reflexivity]. Qed.
Theorem all_nil_beta {n} (E P R z : Term nat n) :
  reduces_to nat n (NB.apply_spine (lift_closed all_nil) [E;P;R;z]) z.
Proof. unfold all_nil; eapply RC.closed_spine_reduce; [repeat constructor|reflexivity]. Qed.
Theorem all_cons_beta {n} (E x L P px a R k : Term nat n) :
  reduces_to nat n (NB.apply_spine (lift_closed all_cons) [E;x;L;P;px;a;R;k])
    (NB.apply_spine a [R;app k px]).
Proof. unfold all_cons; eapply RC.closed_spine_reduce; [repeat constructor|reflexivity]. Qed.
Theorem fill_nil_beta {n} (E P R z : Term nat n) :
  reduces_to nat n (NB.apply_spine (lift_closed fill_nil) [E;P;R;z]) z.
Proof. unfold fill_nil; eapply RC.closed_spine_reduce; [repeat constructor|reflexivity]. Qed.
Theorem fill_cons_beta {n} (E x L f P R z px : Term nat n) :
  reduces_to nat n (NB.apply_spine (lift_closed fill_cons) [E;x;L;f;P;R;z;px])
    (NB.apply_spine f [P;R;z]).
Proof. unfold fill_cons; eapply RC.closed_spine_reduce; [repeat constructor|reflexivity]. Qed.
Theorem guard_tail_beta {n} (E x L y g P px : Term nat n) :
  reduces_to nat n (NB.apply_spine (lift_closed guard_tail) [E;x;L;y;g;P;px])
    (app g P).
Proof. unfold guard_tail; eapply RC.closed_spine_reduce; [repeat constructor|reflexivity]. Qed.

Definition fill_at {n} (E L : Term nat n) := app (app (lift_closed fill) E) L.
Definition guard_at {n} (E L x : Term nat n) := app (app (app (lift_closed guard) E) L) x.
Definition v1 {n} : Term nat (S (S n)) := var (fsucc fzero).
Definition v2 {n} : Term nat (S (S (S n))) := var (fsucc (fsucc fzero)).
Definition v3 {n} : Term nat (S (S (S (S n)))) := var (fsucc (fsucc (fsucc fzero))).
Definition v4 {n} : Term nat (S (S (S (S (S n))))) := var (fsucc (fsucc (fsucc (fsucc fzero)))).
Ltac dictionary_substitution H :=
  unfold fill_at,guard_at,RC.list_at,RC.nil_at,RC.cons_at,V0,v1,v2,v3,v4 in H;
  structural_substitution_in H.

Lemma guard_at_sorted E L x : Typed ε E (𝓤 4) ->
  Typed ε L (RC.list_at 4 E) -> Typed ε x E -> Typed ε (guard_at E L x) (𝓤 6).
Proof.
  intros HE HL HX; pose proof guard_sorted as H.
  change (Typed ε guard (Π (𝓤 4) (Π (RC.list_at 4 V0) (Π v1 (𝓤 6))))) in H.
  pose proof (tApp H HE) as H1; dictionary_substitution H1.
  pose proof (tApp H1 HL) as H2; dictionary_substitution H2.
  pose proof (tApp H2 HX) as H3; dictionary_substitution H3.
  unfold guard_at; rewrite lift_closed_zero; exact H3.
Qed.
Lemma fill_nil_application E : Typed ε E (𝓤 4) ->
  Typed ε (app fill_nil E) (fill_at E (RC.nil_at 4 E)).
Proof.
  intro HE; pose proof fill_nil_typed as H.
  change (Typed ε fill_nil (Π (𝓤 4) (fill_at V0 (RC.nil_at 4 V0)))) in H.
  pose proof (tApp H HE) as H1; dictionary_substitution H1.
  unfold fill_at,RC.nil_at; rewrite !lift_closed_zero; exact H1.
Qed.
Lemma fill_cons_application E x L f : Typed ε E (𝓤 4) -> Typed ε x E ->
  Typed ε L (RC.list_at 4 E) -> Typed ε f (fill_at E L) ->
  Typed ε (app (app (app (app fill_cons E) x) L) f) (fill_at E (RC.cons_at 4 E x L)).
Proof.
  intros HE HX HL HF; pose proof fill_cons_typed as H.
  change (Typed ε fill_cons (Π (𝓤 4) (Π V0 (Π (RC.list_at 4 v1)
    (Π (fill_at v2 V0) (fill_at v3 (RC.cons_at 4 v3 v2 v1))))))) in H.
  pose proof (tApp H HE) as H1; dictionary_substitution H1.
  pose proof (tApp H1 HX) as H2; dictionary_substitution H2.
  pose proof (tApp H2 HL) as H3; dictionary_substitution H3.
  pose proof (tApp H3 HF) as H4; dictionary_substitution H4.
  unfold fill_at,RC.cons_at; rewrite !lift_closed_zero; exact H4.
Qed.
Lemma guard_head_application E x L f : Typed ε E (𝓤 4) -> Typed ε x E ->
  Typed ε L (RC.list_at 4 E) -> Typed ε f (fill_at E L) ->
  Typed ε (app (app (app (app guard_head E) x) L) f)
    (guard_at E (RC.cons_at 4 E x L) x).
Proof.
  intros HE HX HL HF; pose proof guard_head_typed as H.
  change (Typed ε guard_head (Π (𝓤 4) (Π V0 (Π (RC.list_at 4 v1)
    (Π (fill_at v2 V0) (guard_at v3 (RC.cons_at 4 v3 v2 v1) v2)))))) in H.
  pose proof (tApp H HE) as H1; dictionary_substitution H1.
  pose proof (tApp H1 HX) as H2; dictionary_substitution H2.
  pose proof (tApp H2 HL) as H3; dictionary_substitution H3.
  pose proof (tApp H3 HF) as H4; dictionary_substitution H4.
  unfold guard_at,RC.cons_at; rewrite !lift_closed_zero; exact H4.
Qed.
Lemma guard_tail_application E x L y g : Typed ε E (𝓤 4) -> Typed ε x E ->
  Typed ε L (RC.list_at 4 E) -> Typed ε y E -> Typed ε g (guard_at E L y) ->
  Typed ε (app (app (app (app (app guard_tail E) x) L) y) g)
    (guard_at E (RC.cons_at 4 E x L) y).
Proof.
  intros HE HX HL HY HG; pose proof guard_tail_typed as H.
  change (Typed ε guard_tail (Π (𝓤 4) (Π V0 (Π (RC.list_at 4 v1)
    (Π v2 (Π (guard_at v3 v1 V0) (guard_at v4 (RC.cons_at 4 v4 v3 v2) v1))))))) in H.
  pose proof (tApp H HE) as H1; dictionary_substitution H1.
  pose proof (tApp H1 HX) as H2; dictionary_substitution H2.
  pose proof (tApp H2 HL) as H3; dictionary_substitution H3.
  pose proof (tApp H3 HY) as H4; dictionary_substitution H4.
  pose proof (tApp H4 HG) as H5; dictionary_substitution H5.
  unfold guard_at,RC.cons_at; rewrite !lift_closed_zero; exact H5.
Qed.

(** Standard membership is constructed without a branch package or checker.
    The only premise about entries is their original typing at the carrier. *)
Fixpoint quote_fill (E : closed_term) (xs : list closed_term) : closed_term :=
  match xs with
  | [] => app fill_nil E
  | x::xs => app (app (app (app fill_cons E) x) (RC.quote_list 4 E xs)) (quote_fill E xs)
  end.
Theorem quote_fill_typed E xs : Typed ε E (𝓤 4) ->
  Forall (fun x => Typed ε x E) xs ->
  Typed ε (quote_fill E xs) (fill_at E (RC.quote_list 4 E xs)).
Proof.
  intros HE HX; induction HX; cbn [quote_fill RC.quote_list].
  - apply fill_nil_application,HE.
  - apply fill_cons_application; auto.
    apply RC.quote_list_typed; auto.
Qed.
Fixpoint quote_guard (E : closed_term) (xs : list closed_term) (i : nat) : closed_term :=
  match xs with
  | [] => FD.padding_witness
  | x::xs => match i with
    | 0 => app (app (app (app guard_head E) x) (RC.quote_list 4 E xs)) (quote_fill E xs)
    | S j => app (app (app (app (app guard_tail E) x) (RC.quote_list 4 E xs))
        (nth j xs FD.padding_witness)) (quote_guard E xs j)
    end
  end.
Theorem quote_guard_typed E xs i x : Typed ε E (𝓤 4) ->
  Forall (fun y => Typed ε y E) xs -> nth_error xs i = Some x ->
  Typed ε (quote_guard E xs i) (guard_at E (RC.quote_list 4 E xs) x).
Proof.
  intros HE HX; revert i x; induction HX as [|y xs HY HX IH]; intros i x Hnth.
  - destruct i; discriminate Hnth.
  - destruct i as [|i]; cbn [quote_guard RC.quote_list].
    + cbn [nth_error] in Hnth; injection Hnth as <-.
      apply guard_head_application; auto using quote_fill_typed.
      apply RC.quote_list_typed; auto.
    + cbn [nth_error] in Hnth.
      assert (En : @nth closed_term i xs FD.padding_witness = x).
      { apply Stdlib.Lists.List.nth_error_nth; exact Hnth. }
      rewrite En; apply guard_tail_application; auto.
      * apply RC.quote_list_typed; auto.
      * apply Forall_forall with (x:=x) in HX; [exact HX|].
        apply nth_error_In with (n:=i); exact Hnth.
Qed.

(** Conversion changes only the represented dictionary expression.  It does
    not change admission into a branch/soundness premise. *)
Theorem quote_guard_convert_typed E xs L i x : Typed ε E (𝓤 4) ->
  Forall (fun y => Typed ε y E) xs -> Typed ε L (RC.list_at 4 E) ->
  RC.quote_list 4 E xs =ᵝ L -> nth_error xs i = Some x ->
  Typed ε (quote_guard E xs i) (guard_at E L x).
Proof.
  intros HE HX HL HB HI; eapply typ_conv.
  - exact (quote_guard_typed E xs i x HE HX HI).
  - apply guard_at_sorted; auto.
    apply Forall_forall with (x:=x) in HX; [exact HX|].
    apply nth_error_In with (n:=i); exact HI.
  - unfold guard_at; apply beta_app; [|reflexivity].
    apply beta_app; [reflexivity|exact HB].
Qed.

End ClauseDictionaryInterface.
