(** Ordered occurrence-context substitution. Replacement contexts are consumed
    exactly once per selected entry; no exchange or idempotence is imposed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Sorting.Permutation Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceTyping.
Import ListNotations.

Module ResourceSubstitutionSplice.
Import ResourceTyping.ResourceTyping.

Fixpoint selected_types (k:nat) (G:context) : list code :=
  match G with
  | [] => []
  | (i,A)::G => if Nat.eqb i k then A::selected_types k G
               else selected_types k G
  end.
Definition lift_context k (G:context) : context :=
  map (fun p => (k + fst p,snd p)) G.
Definition lower_index k i := if Nat.ltb i k then i else Nat.pred i.
Fixpoint splice k (G:context) (Ds:list context) : option context :=
  match G with
  | [] => match Ds with [] => Some [] | _ => None end
  | (i,A)::G =>
      if Nat.eqb i k then
        match Ds with
        | [] => None
        | D::Ds => option_map (fun H => lift_context k D ++ H) (splice k G Ds)
        end
      else option_map (fun H => (lower_index k i,A)::H) (splice k G Ds)
  end.

Lemma selected_types_app k G D :
  selected_types k (G++D)=selected_types k G++selected_types k D.
Proof.
  induction G as[|[i A]G IH];cbn[selected_types List.app];[reflexivity|].
  destruct(i=?k);cbn[List.app];now rewrite IH.
Qed.
Lemma selected_types_outer k G :
  selected_types (S k) G=selected_types k (outer G).
Proof.
  induction G as[|[i A]G IH];[reflexivity|].
  destruct i;cbn[selected_types outer Nat.eqb];[exact IH|].
  destruct(i=?k);cbn;now rewrite IH.
Qed.
Lemma bound_selected G :
  bound G=fold_right rcons rnil (selected_types 0 G).
Proof.
  induction G as[|[i A]G IH];[reflexivity|].
  destruct i;cbn[bound selected_types Nat.eqb fold_right];now rewrite IH.
Qed.
Lemma lift_context_zero G : lift_context 0 G=G.
Proof.
  unfold lift_context;induction G as[|[i A]G IH];cbn.
  - reflexivity.
  - cbn in IH;now rewrite IH.
Qed.
Lemma lift_context_succ k G : lift_context(S k)G=shifted(lift_context k G).
Proof. unfold lift_context,shifted;rewrite map_map;apply map_ext;intros[i A];reflexivity. Qed.
Lemma outer_app G D : outer(G++D)=outer G++outer D.
Proof. induction G as[|[i A]G IH];[reflexivity|];destruct i;cbn[outer List.app];now rewrite IH. Qed.
Lemma bound_shifted_prefix G D : bound(shifted G++D)=bound D.
Proof. induction G as[|[i A]G IH];cbn[shifted map fst snd List.app bound]in *;auto. Qed.
Lemma outer_shifted G : outer(shifted G)=G.
Proof.
  induction G as[|[i A]G IH];[reflexivity|].
  change((i,A)::outer(shifted G)=(i,A)::G);now rewrite IH.
Qed.
Lemma lower_index_zero i : lower_index 0(S i)=i.
Proof. reflexivity. Qed.
Lemma lower_index_succ k i : i<>k -> lower_index(S k)(S i)=S(lower_index k i).
Proof.
  intro H;unfold lower_index.
  change((if i<?k then S i else i)=S(if i<?k then i else Nat.pred i)).
  destruct(i<?k)eqn:E;[reflexivity|].
  destruct i;[apply Nat.ltb_ge in E;lia|reflexivity].
Qed.

Lemma splice_length k G Ds H : splice k G Ds=Some H ->
  length Ds=length(selected_types k G).
Proof.
  revert Ds H;induction G as[|[i A]G IH];intros Ds H E.
  - destruct Ds;[reflexivity|discriminate].
  - cbn[splice selected_types]in *;destruct(i=?k).
    + destruct Ds as[|D Ds];[discriminate|].
      destruct(splice k G Ds)as[K|]eqn:HK;[|discriminate].
      cbn[length];f_equal;eapply IH;exact HK.
    + destruct(splice k G Ds)as[K|]eqn:HK;[|discriminate].
      eapply IH;exact HK.
Qed.
Lemma splice_complete k G Ds : length Ds=length(selected_types k G) ->
  exists H,splice k G Ds=Some H.
Proof.
  revert Ds;induction G as[|[i A]G IH];intros Ds E.
  - destruct Ds;[exists [];reflexivity|discriminate].
  - cbn[splice selected_types]in *;destruct(i=?k).
    + destruct Ds as[|D Ds];[discriminate|].
      cbn[length]in E;injection E as E.
      destruct(IH Ds E)as[H HH];rewrite HH;now eexists.
    + destruct(IH Ds E)as[H HH];rewrite HH;now eexists.
Qed.
Lemma splice_app k G D Gs Ds H K :
  splice k G Gs=Some H -> splice k D Ds=Some K ->
  splice k(G++D)(Gs++Ds)=Some(H++K).
Proof.
  revert Gs H;induction G as[|[i A]G IH];intros Gs H E F.
  - destruct Gs;[|discriminate];inversion E;subst;exact F.
  - cbn[splice]in E;cbn[splice List.app].
    destruct(i=?k).
    + destruct Gs as[|Q Gs];[discriminate|].
      destruct(splice k G Gs)as[J|]eqn:EJ;[|discriminate].
      inversion E;subst H;cbn[List.app];rewrite(IH Gs J EJ F).
      cbn[option_map];now rewrite app_assoc.
    + destruct(splice k G Gs)as[J|]eqn:EJ;[|discriminate].
      inversion E;subst H;rewrite(IH Gs J EJ F);reflexivity.
Qed.

Lemma splice_bound k G Ds H : splice(S k)G Ds=Some H -> bound H=bound G.
Proof.
  revert Ds H;induction G as[|[i A]G IH];intros Ds H E.
  - destruct Ds;inversion E;reflexivity.
  - cbn[splice]in E;destruct(i=?S k)eqn:Ei.
    + apply Nat.eqb_eq in Ei;subst i.
      destruct Ds as[|D Ds];[discriminate|].
      destruct(splice(S k)G Ds)as[K|]eqn:EK;[|discriminate].
      inversion E;subst H;rewrite lift_context_succ,bound_shifted_prefix.
      cbn[bound];eapply IH;exact EK.
    + apply Nat.eqb_neq in Ei.
      destruct(splice(S k)G Ds)as[K|]eqn:EK;[|discriminate].
      inversion E;subst H;destruct i.
      * change(rcons A(bound K)=rcons A(bound G));f_equal;eapply IH;exact EK.
      * rewrite lower_index_succ by lia;cbn[bound];eapply IH;exact EK.
Qed.
Lemma splice_outer k G Ds H : splice(S k)G Ds=Some H ->
  splice k(outer G)Ds=Some(outer H).
Proof.
  revert Ds H;induction G as[|[i A]G IH];intros Ds H E.
  - destruct Ds;inversion E;reflexivity.
  - cbn[splice]in E;destruct(i=?S k)eqn:Ei.
    + apply Nat.eqb_eq in Ei;subst i.
      destruct Ds as[|D Ds];[discriminate|].
      destruct(splice(S k)G Ds)as[K|]eqn:EK;[|discriminate].
      inversion E;subst H;cbn[outer splice];rewrite Nat.eqb_refl,(IH Ds K EK).
      rewrite lift_context_succ,outer_app,outer_shifted;reflexivity.
    + apply Nat.eqb_neq in Ei.
      destruct(splice(S k)G Ds)as[K|]eqn:EK;[|discriminate].
      inversion E;subst H;destruct i.
      * change(splice k(outer G)Ds=Some(outer K));eapply IH;exact EK.
      * rewrite lower_index_succ by lia;cbn[outer splice].
        assert((i=?k)=false)as Eik by(apply Nat.eqb_neq;lia).
        rewrite Eik,(IH Ds K EK);reflexivity.
Qed.
Lemma splice_lift k G Ds H : splice k(outer G)Ds=Some H ->
  exists K,splice(S k)G Ds=Some K /\ bound K=bound G /\ outer K=H.
Proof.
  intro E;pose proof(splice_length k(outer G)Ds H E)as HL.
  rewrite <-selected_types_outer in HL.
  destruct(splice_complete(S k)G Ds HL)as[K EK].
  exists K;split;[exact EK|];split;[eapply splice_bound;exact EK|].
  pose proof(splice_outer k G Ds K EK)as EO;rewrite E in EO;now inversion EO.
Qed.
Lemma splice_zero_permutation G Ds H : splice 0 G Ds=Some H ->
  Permutation H(outer G++concat Ds).
Proof.
  revert Ds H;induction G as[|[i A]G IH];intros Ds H E.
  - destruct Ds;inversion E;constructor.
  - destruct i;cbn[splice Nat.eqb]in E.
    + destruct Ds as[|D Ds];[discriminate|].
      destruct(splice 0 G Ds)as[K|]eqn:EK;[|discriminate].
      inversion E;subst H;rewrite lift_context_zero.
      cbn[outer concat];eapply Permutation_trans.
      * apply Permutation_app_head;eapply IH;exact EK.
      * rewrite !app_assoc;apply Permutation_app_tail;apply Permutation_app_comm.
    + destruct(splice 0 G Ds)as[K|]eqn:EK;[|discriminate].
      inversion E;subst H;cbn[outer List.app lower_index Nat.ltb Nat.pred].
      constructor;eapply IH;exact EK.
Qed.

Print Assumptions splice_complete.
Print Assumptions splice_app.
Print Assumptions splice_bound.
Print Assumptions splice_outer.
Print Assumptions splice_lift.
Print Assumptions splice_zero_permutation.
End ResourceSubstitutionSplice.
