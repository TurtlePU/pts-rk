(** Source compression preserves the footprint used by the compiler bound.
    Equality transports in the original dependent source are accounted for. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import ExplicitJudgments ExplicitRuleCodes
  ExplicitSourceSize ExplicitSourceCompression SortRenaming RankCompression CertificateMass.

Module ExplicitCompressedSize.
Import ExplicitJudgments.ExplicitJudgments ExplicitRuleCodes.ExplicitRuleCodes
  ExplicitSourceSize.ExplicitSourceSize ExplicitSourceCompression.ExplicitSourceCompression
  CertificateMass.CertificateMass.

Lemma relabel_nodes rho n (t : Term nat n) : nodes (relabel rho t) = nodes t.
Proof. induction t; cbn [relabel nodes]; congruence. Qed.
Lemma relabel_context_mass rho n (G : Ctx nat n) : context_mass (relabel_context rho G) = context_mass G.
Proof. induction G; cbn [context_mass relabel_context]; rewrite ?relabel_nodes; congruence. Qed.
Lemma relabel_subst_nodes rho n (t : Term nat (S n)) u :
  nodes (subst (relabel rho t) (relabel rho u)) = nodes (subst t u).
Proof. rewrite <- relabel_subst; apply relabel_nodes. Qed.

Lemma typing_type_cast n G t A B (p : @typ n G t B) (E : A = B) :
  typing_size (eq_rect_r (fun T => typ G t T) p E) = typing_size p.
Proof. destruct E; reflexivity. Qed.
Lemma typing_rank_cast n G t a b (p : @typ n G t (𝓤 b)) (E : a = b) :
  typing_size (eq_rect_r (fun k => typ G t (𝓤 k)) p E) = typing_size p.
Proof. destruct E; reflexivity. Qed.
Lemma equality_type_cast n G t u A B (p : @equal n G t u B) (E : A = B) :
  equality_size (eq_rect_r (fun T => equal G t u T) p E) = equality_size p.
Proof. destruct E; reflexivity. Qed.
Lemma equality_rank_cast n G t u a b (p : @equal n G t u (𝓤 b)) (E : a = b) :
  equality_size (eq_rect_r (fun k => equal G t u (𝓤 k)) p E) = equality_size p.
Proof. destruct E; reflexivity. Qed.
Lemma equality_target_cast n G t u v A (p : @equal n G t v A) (E : u = v) :
  equality_size (eq_rect_r (fun T => equal G t T A) p E) = equality_size p.
Proof. destruct E; reflexivity. Qed.

Theorem compressed_size :
  (forall n G (d : @wf n G) support H,
    context_size (map_context support d H) = context_size d) /\
  (forall n G t A (d : @typ n G t A) support H,
    typing_size (map_typing support d H) = typing_size d) /\
  (forall n G t u A (d : @equal n G t u A) support H,
    equality_size (map_equal support d H) = equality_size d).
Proof.
  apply certificate_induction; intros.
  all: cbn [map_context map_typing map_equal].
  all: fold (@map_context support) (@map_typing support) (@map_equal support).
  all: repeat match goal with
    | |- typing_size (eq_rect_r ?F ?p ?E) = _ =>
      etransitivity; [first [exact (typing_rank_cast _ _ _ _ _ p E)|exact (typing_type_cast _ _ _ _ _ p E)]|]
    | |- equality_size (eq_rect_r ?F ?p ?E) = _ =>
      etransitivity; [first [exact (equality_rank_cast _ _ _ _ _ _ p E)|
        exact (equality_type_cast _ _ _ _ _ _ p E)|exact (equality_target_cast _ _ _ _ _ _ p E)]|]
    end.
  all: repeat first [rewrite typing_type_cast | rewrite typing_rank_cast |
    rewrite equality_type_cast | rewrite equality_rank_cast | rewrite equality_target_cast].
  all: cbn [context_size typing_size equality_size].
  all: fold (@map_context support) (@map_typing support) (@map_equal support).
  all: repeat match goal with IH : forall support H, _ = _ |- _ => rewrite IH; clear IH end.
  all: repeat match goal with
    | IH : forall s H, _ = _ |- context [@typing_size ?n ?G ?t ?A (@map_typing ?s ?k ?D ?u ?B ?d ?H)] =>
      let E := fresh "Esize" in
      assert (E : @typing_size n G t A (@map_typing s k D u B d H) = typing_size d)
        by exact (IH s H); rewrite E; clear E
    | IH : forall s H, _ = _ |- context [@equality_size ?n ?G ?t ?u ?A (@map_equal ?s ?k ?D ?v ?w ?B ?d ?H)] =>
      let E := fresh "Esize" in
      assert (E : @equality_size n G t u A (@map_equal s k D v w B d H) = equality_size d)
        by exact (IH s H); rewrite E; clear E
    end.
  all: unfold local_mass; cbn [judgment_mass instance_mass conclusion nodes context_mass].
  all: rewrite ?relabel_nodes, ?relabel_context_mass, <- ?relabel_subst, <- ?relabel_index.
  all: rewrite ?relabel_nodes, ?relabel_subst_nodes; try reflexivity.
Qed.

End ExplicitCompressedSize.
Print Assumptions ExplicitCompressedSize.compressed_size.
