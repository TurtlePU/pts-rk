(** Successful full-source parsing is canonical. Reconstruction retains the
    actual accepted tree, including every premise and literal rule field. *)
From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import StructuralCodes ContextLookupCodes
  ExplicitJudgments ExplicitRuleCodes ExplicitProofChecker ExplicitProofReconstruction.
Import ListNotations.

Module ExplicitSourceRoundtrip.
Import ContextLookupCodes.ContextLookupCodes ExplicitJudgments.ExplicitJudgments
  ExplicitRuleCodes.ExplicitRuleCodes ExplicitProofChecker.ExplicitProofChecker
  ExplicitProofReconstruction.ExplicitProofReconstruction.

Lemma list_decode_encode c : forall xs, decode_list c = Some xs -> encode_list xs = c.
Proof.
  induction c as [tag|a IHa b IHb]; intros xs H.
  - destruct tag; cbn [decode_list] in H; try discriminate; inversion H; reflexivity.
  - cbn [decode_list] in H; parse_options H; inversion H; subst.
    cbn [encode_list]; f_equal; apply IHb; reflexivity.
Qed.

Ltac inverse_fields H :=
  cbn [decode_fields] in H;
  repeat match goal with
  | xs : list code |- _ =>
    let x := fresh "x" in destruct xs as [|x xs]; cbn [decode_fields] in H; try discriminate
  end;
  parse_options H; inversion H; subst; cbn [encode_instance]; unfold fields;
  repeat first [
    match goal with E : decode_fin _ _ = Some _ |- _ =>
      rewrite (fin_decode_number _ _ _ E); clear E end |
    match goal with E : decode_nat _ = Some _ |- _ =>
      rewrite (nat_decode_encode _ _ E); clear E end |
    match goal with E : decode_ctx _ _ = Some _ |- _ =>
      rewrite (ctx_decode_encode _ _ _ E); clear E end |
    match goal with E : decode_term _ _ = Some _ |- _ =>
      rewrite (term_decode_encode _ _ _ E); clear E end]; reflexivity.
Ltac split_rules count k H :=
  lazymatch count with
  | O => cbn [decode_fields] in H; discriminate
  | S ?count' => destruct k as [|k]; [inverse_fields H|split_rules count' k H]
  end.

Lemma fields_decode_encode k xs r : decode_fields k xs = Some r ->
  encode_instance r = Pair (encode_nat k) (encode_list xs).
Proof. intro H; split_rules 16 k H. Qed.

Theorem instance_decode_encode c r : decode_instance c = Some r -> encode_instance r = c.
Proof.
  destruct c as [tag|k xs]; intro H; [discriminate|].
  cbn [decode_instance] in H; parse_options H.
  rewrite (fields_decode_encode _ _ _ H).
  f_equal; [eapply nat_decode_encode|eapply list_decode_encode]; eassumption.
Qed.

Definition quote_derivation j : derivation j -> code :=
  match j with
  | ContextJudgment G => fun d => quote_context d
  | TypingJudgment G t A => fun d => quote_typing d
  | EqualityJudgment G t u A => fun d => quote_equality d
  end.
Definition quote_raw c (d : raw_derivation c) := quote_derivation (projT1 d) (snd (projT2 d)).
Fixpoint quote_premises js : premise_data js -> list code :=
  match js with
  | [] => fun _ => []
  | j :: js => fun ds => quote_derivation j (fst ds) :: quote_premises js (snd ds)
  end.

Lemma claim_quote c j (d : raw_derivation c) E :
  quote_derivation j (recover_claim c j d E) = quote_raw c d.
Proof.
  destruct d as [k [EK d]]; cbn [recover_claim quote_raw projT1 projT2 fst snd].
  generalize (judgment_injective k j (eq_trans EK E)); intro F; destruct F; reflexivity.
Qed.

Lemma build_quote r (ds : premise_data (premises r)) :
  quote_derivation (conclusion r) (build_rule r ds) = node r (quote_premises (premises r) ds).
Proof.
  destruct r; cbn [premises premise_data] in ds;
    repeat match goal with ds : (_ * _)%type |- _ => destruct ds end;
    reflexivity.
Qed.

Lemma children_quote rec get
  (HG : forall c H, quote_raw (claim c) (get c H) = c) :
  forall js ps H,
    quote_premises js (recover_children rec get js ps H) = ps.
Proof.
  induction js as [|j js IH]; intros [|p ps] H; try discriminate; [reflexivity|].
  cbn [recover_children quote_premises].
  repeat first [progress cbn [fst snd] |
    match goal with |- context [match ?H with conj _ _ => _ end] => destruct H end].
  rewrite claim_quote, HG; f_equal; apply IH.
Qed.

Theorem reconstruction_quote fuel c (H : check_tree fuel c = true) :
  quote_raw (claim c) (recover_tree fuel c H) = c.
Proof.
  revert c H; induction fuel as [|fuel IH]; intros c H; [discriminate|].
  destruct c as [tag|j [tag|r ps]]; try discriminate.
  cbn [recover_tree].
  cbn [check_tree] in H.
  revert H; destruct (decode_instance r) as [ri|] eqn:ER; intro H; [|discriminate].
  revert H; destruct (decode_list ps) as [children|] eqn:EP; intro H; [|discriminate].
  pose proof (proj1 (andb_true_iff _ _) H) as [HC HP]; apply code_eqb_true in HC.
  repeat first [progress cbn [quote_raw projT1 projT2 fst snd] |
    match goal with |- context [match ?H with conj _ _ => _ end] => destruct H end].
  unfold quote_raw at 1; cbn [projT1 projT2 snd].
  rewrite build_quote, children_quote by exact IH.
  unfold node; rewrite (instance_decode_encode _ _ ER), (list_decode_encode _ _ EP), <- HC.
  reflexivity.
Qed.

End ExplicitSourceRoundtrip.
Print Assumptions ExplicitSourceRoundtrip.instance_decode_encode.
Print Assumptions ExplicitSourceRoundtrip.build_quote.
Print Assumptions ExplicitSourceRoundtrip.reconstruction_quote.
