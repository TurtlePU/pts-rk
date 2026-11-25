(** A uniform cap for every rank and annotated term written in the full
    source, before certificate copying. Compression supplies this cap. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Rank Literals.
From PTSrk.SelfConsistency Require Import ExplicitJudgments ExplicitRuleCodes
  ExplicitSourceCompression SortRenaming RankCompression CertificateRankBounds.
Import ListNotations.

Module ExplicitSourceRanks.
Import RankEstimate ExplicitJudgments.ExplicitJudgments ExplicitRuleCodes.ExplicitRuleCodes
  ExplicitSourceCompression.ExplicitSourceCompression CertificateRankBounds.CertificateRankBounds.

Definition instance_literals r :=
  match r with
  | REmpty => 0
  | RExtend G A a => maximum [context_rank G;maxRankLiteral A;a]
  | RSort G i => Nat.max (context_rank G) i
  | RVariable G _ => context_rank G
  | RProduct G A B a b => maximum [context_rank G;maxRankLiteral A;maxRankLiteral B;a;b]
  | RLambda G A B t a b => maximum [context_rank G;maxRankLiteral A;maxRankLiteral B;maxRankLiteral t;a;b]
  | RApplication G A B f u => maximum [context_rank G;maxRankLiteral A;maxRankLiteral B;maxRankLiteral f;maxRankLiteral u]
  | RConversion G t A B a => maximum [context_rank G;maxRankLiteral t;maxRankLiteral A;maxRankLiteral B;a]
  | RReflexivity G t A => maximum [context_rank G;maxRankLiteral t;maxRankLiteral A]
  | RSymmetry G t u A => maximum [context_rank G;maxRankLiteral t;maxRankLiteral u;maxRankLiteral A]
  | RTransitivity G t u v A => maximum [context_rank G;maxRankLiteral t;maxRankLiteral u;maxRankLiteral v;maxRankLiteral A]
  | RBeta G A B t u a b => maximum [context_rank G;maxRankLiteral A;maxRankLiteral B;maxRankLiteral t;maxRankLiteral u;a;b]
  | RProductEquality G A A' B B' a b => maximum [context_rank G;maxRankLiteral A;maxRankLiteral A';maxRankLiteral B;maxRankLiteral B';a;b]
  | RLambdaEquality G A A' B t t' a b => maximum [context_rank G;maxRankLiteral A;maxRankLiteral A';maxRankLiteral B;maxRankLiteral t;maxRankLiteral t';a;b]
  | RApplicationEquality G A B f f' u u' => maximum [context_rank G;maxRankLiteral A;maxRankLiteral B;maxRankLiteral f;maxRankLiteral f';maxRankLiteral u;maxRankLiteral u']
  | REqualityConversion G t u A B a => maximum [context_rank G;maxRankLiteral t;maxRankLiteral u;maxRankLiteral A;maxRankLiteral B;a]
  end.
Fixpoint context_literals {n G} (d : @wf n G) : nat :=
  match d with
  | wf_empty => 0
  | wf_extend G A a p => Nat.max (instance_literals (RExtend G A a)) (typing_literals p)
  end
with typing_literals {n G t A} (d : @typ n G t A) : nat :=
  match d with
  | typ_sort G i p => Nat.max (instance_literals (RSort G i)) (context_literals p)
  | typ_variable G i p => Nat.max (instance_literals (RVariable G i)) (context_literals p)
  | typ_product G A B a b p q => maximum [instance_literals (RProduct G A B a b);typing_literals p;typing_literals q]
  | typ_lambda G A B t a b p q s => maximum [instance_literals (RLambda G A B t a b);typing_literals p;typing_literals q;typing_literals s]
  | typ_application G A B f u p q => maximum [instance_literals (RApplication G A B f u);typing_literals p;typing_literals q]
  | typ_conversion G t A B a p q => maximum [instance_literals (RConversion G t A B a);typing_literals p;equality_literals q]
  end
with equality_literals {n G t u A} (d : @equal n G t u A) : nat :=
  match d with
  | equal_reflexive G t A p => Nat.max (instance_literals (RReflexivity G t A)) (typing_literals p)
  | equal_symmetric G t u A p => Nat.max (instance_literals (RSymmetry G t u A)) (equality_literals p)
  | equal_transitive G t u v A p q => maximum [instance_literals (RTransitivity G t u v A);equality_literals p;equality_literals q]
  | equal_beta G A B t u a b p q s v => maximum [instance_literals (RBeta G A B t u a b);typing_literals p;typing_literals q;typing_literals s;typing_literals v]
  | equal_product G A A' B B' a b p q => maximum [instance_literals (RProductEquality G A A' B B' a b);equality_literals p;equality_literals q]
  | equal_lambda G A A' B t t' a b p q s => maximum [instance_literals (RLambdaEquality G A A' B t t' a b);equality_literals p;equality_literals q;typing_literals s]
  | equal_application G A B f f' u u' p q => maximum [instance_literals (RApplicationEquality G A B f f' u u');equality_literals p;equality_literals q]
  | equal_conversion G t u A B a p q => maximum [instance_literals (REqualityConversion G t u A B a);equality_literals p;equality_literals q]
  end.

Lemma relabel_literal_bound rho R (HR : forall r, rho r <= R) n (t : Term nat n) :
  maxRankLiteral (relabel rho t) <= R.
Proof. induction t;cbn [maxRankLiteral relabel];auto;lia. Qed.
Lemma relabel_context_bound rho R (HR : forall r, rho r <= R) n (G : Ctx nat n) :
  context_rank (relabel_context rho G) <= R.
Proof.
  induction G;cbn [context_rank relabel_context];[lia|].
  apply Nat.max_lub;[exact IHG|apply relabel_literal_bound;exact HR].
Qed.

Lemma typing_type_cast n G t A B (p : @typ n G t B) (E : A = B) :
  typing_literals (eq_rect_r (fun T => typ G t T) p E) = typing_literals p.
Proof. destruct E; reflexivity. Qed.
Lemma typing_rank_cast n G t a b (p : @typ n G t (𝓤 b)) (E : a = b) :
  typing_literals (eq_rect_r (fun k => typ G t (𝓤 k)) p E) = typing_literals p.
Proof. destruct E; reflexivity. Qed.
Lemma equality_type_cast n G t u A B (p : @equal n G t u B) (E : A = B) :
  equality_literals (eq_rect_r (fun T => equal G t u T) p E) = equality_literals p.
Proof. destruct E; reflexivity. Qed.
Lemma equality_rank_cast n G t u a b (p : @equal n G t u (𝓤 b)) (E : a = b) :
  equality_literals (eq_rect_r (fun k => equal G t u (𝓤 k)) p E) = equality_literals p.
Proof. destruct E; reflexivity. Qed.
Lemma equality_target_cast n G t u v A (p : @equal n G t v A) (E : u = v) :
  equality_literals (eq_rect_r (fun T => equal G t T A) p E) = equality_literals p.
Proof. destruct E; reflexivity. Qed.

Theorem compressed_literals :
  (forall n G (d : @wf n G) support H R, (forall r, compress support r <= R) ->
    context_literals (map_context support d H) <= R) /\
  (forall n G t A (d : @typ n G t A) support H R, (forall r, compress support r <= R) ->
    typing_literals (map_typing support d H) <= R) /\
  (forall n G t u A (d : @equal n G t u A) support H R, (forall r, compress support r <= R) ->
    equality_literals (map_equal support d H) <= R).
Proof.
  apply certificate_induction;intros.
  all: cbn [map_context map_typing map_equal];
    fold (@map_context support) (@map_typing support) (@map_equal support).
  all: repeat match goal with
    | |- typing_literals (eq_rect_r ?F ?p ?E) <= _ =>
      eapply Nat.le_trans; [apply Nat.eq_le_incl;
        first [exact (typing_rank_cast _ _ _ _ _ p E)|exact (typing_type_cast _ _ _ _ _ p E)]|]
    | |- equality_literals (eq_rect_r ?F ?p ?E) <= _ =>
      eapply Nat.le_trans; [apply Nat.eq_le_incl;
        first [exact (equality_rank_cast _ _ _ _ _ _ p E)|
          exact (equality_type_cast _ _ _ _ _ _ p E)|exact (equality_target_cast _ _ _ _ _ _ p E)]|]
    end.
  all: cbn [context_literals typing_literals equality_literals instance_literals maximum fold_right];
    fold (@map_context support) (@map_typing support) (@map_equal support).
  all: repeat apply Nat.max_lub;try lia;
    eauto using relabel_literal_bound, relabel_context_bound.
Qed.

End ExplicitSourceRanks.
Print Assumptions ExplicitSourceRanks.compressed_literals.
