From Stdlib Require Import List PeanoNat.
From PTSrk Require Import -(notations) Syntax Context Typing Ranks.
From PTSrk Require Import Congruence Reduction AbstractRewriting DefEq.
From PTSrk.MM0Compiler.Explicit Require Import Scoped.
From PTSrk.MM0Compiler.Explicit Require Sharing GroundCalls.
Import ListNotations.

(** Templates are in primitive vocabulary after expansion of earlier
    definitions. A regular hole is substituted under binders, intentionally:
    MM0 definition arguments need not satisfy the DV rule for theorem calls. *)
Fixpoint free (ds:nat->list nat) (e:expr) i : Prop := match e with
| atom a=>a=i | formal k=>In i (ds k) | symbol _=>False
| ap f x=>free ds f i \/ free ds x i | bind _ a t=>a<>i /\ free ds t i end.
Definition names := uses (fun _=>[]).
Lemma free_occurs ds e a : free ds e a -> In a (uses ds e).
Proof. induction e; cbn in *; intros H; auto; try contradiction.
  - apply in_or_app; destruct H; auto.
  - right; now apply IHe,H.
Qed.
Lemma free_in_names e a : free (fun _=>[]) e a -> In a (names e).
Proof. apply free_occurs. Qed.
Lemma free_atom ds e a : free (fun _=>[]) e a -> free ds e a.
Proof. induction e; cbn; intuition. Qed.

(** This is the free-dependency calculation for a definition applied to
    arbitrary operands. Formal atoms may have identical images. *)
Theorem substitution_support ds caller ren args e a :
  free caller (instance ren args e) a ->
  (exists i, free ds e i /\ ren i=a) \/
  (exists k, free caller (args k) a /\ ~In a (map ren (ds k))).
Proof.
  induction e; cbn; intro H.
  - left; eauto.
  - destruct (in_dec Nat.eq_dec a (map ren (ds slot))) as [I|I]; [left|right; eauto].
    apply in_map_iff in I as [i [R I]]; eauto.
  - contradiction.
  - destruct H as [H|H]; [apply IHe1 in H|apply IHe2 in H];
      destruct H as [[i [F E]]|X]; [left; exists i|right|left; exists i|right]; auto.
  - destruct H as [D H]; apply IHe in H as [[i [F E]]|X]; [left; exists i|now right].
    split; [split; [congruence|exact F]|exact E].
Qed.

Section Meaning.
Variable b:nat.
Variables car op:nat->Term nat b.
Variable ds:nat->list nat.
Variable F:nat->family b.
Local Abbreviation val := (read b car op ds F).
Theorem free_support e n (s:sub b n) r q :
  (forall a, free ds e a -> r a=q a) -> val e s r=val e s q.
Proof.
  revert n s r q; induction e; cbn; intros n s r q H; auto.
  - f_equal; apply map_ext_in; auto.
  - f_equal; [apply IHe1|apply IHe2]; auto.
  - f_equal; apply IHe; intros j J; unfold enter,put.
    destruct (Nat.eq_dec j key); [reflexivity|f_equal; apply H; split; congruence].
Qed.

(** Renaming the fresh dummies of the unfolded body does not rename caller
    operands. The two maps may identify any of the public atom formals. *)
Section Fresh.
Variables (l r:nat->nat) (args:nat->expr) (local:nat->bool).
Variable known:nat->Prop.
Hypothesis fixed : forall i, known i -> local i=false -> l i=r i.
Hypothesis distinct_l : forall i j, known i -> known j -> local i=true -> l i=l j -> i=j.
Hypothesis distinct_r : forall i j, known i -> known j -> local i=true -> r i=r j -> i=j.
Hypothesis apart : forall i k a, known i -> local i=true -> free ds (args k) a -> l i<>a /\ r i<>a.
Lemma same_keys i j : known i -> known j -> (l i=l j <-> r i=r j).
Proof.
  intros I J. destruct (local i) eqn:A, (local j) eqn:B;
  try solve [split; intro X; [pose proof (distinct_l i j I J A X)|pose proof (distinct_r i j I J A X)]; congruence].
  - split; intro X; [assert (j=i) by (apply distinct_l; auto)|assert (j=i) by (apply distinct_r; auto)]; congruence.
  - now rewrite (fixed i I A),(fixed j J B).
Qed.
Lemma operand_keys i k a : known i -> free ds (args k) a -> (l i=a <-> r i=a).
Proof. intros I A. destruct (local i) eqn:D; [destruct (apart i k a I D A); tauto|now rewrite (fixed i I D)]. Qed.
Lemma read_renamed e :
  (forall i, In i (names e) -> known i) ->
  forall n (s:sub b n) p q,
  (forall i, free (fun _=>[]) e i -> p (l i)=q (r i)) ->
  (forall k a, free ds (args k) a -> p a=q a) ->
  val (instance l args e) s p=val (instance r args e) s q.
Proof.
  induction e; cbn [names uses free instance read]; intros K n s p q E V.
  - apply E; reflexivity.
  - apply free_support,V.
  - reflexivity.
  - f_equal; [apply IHe1|apply IHe2]; auto; intros; first [apply K,in_or_app|apply E]; auto.
  - f_equal; apply IHe; [intros; apply K; now right| |].
    + intros i I. assert (Ki:known i) by (apply K; right; now apply free_in_names).
      assert (B:=same_keys i key Ki (K key (or_introl eq_refl))).
      unfold enter,put. destruct (Nat.eq_dec (l i) (l key)),(Nat.eq_dec (r i) (r key));
        first [reflexivity | exfalso; tauto | f_equal; apply E; split; [congruence|exact I]].
    + intros k a A. assert (B:=operand_keys key k a (K key (or_introl eq_refl)) A).
      unfold enter,put. destruct (Nat.eq_dec a (l key)) as [L|L],(Nat.eq_dec a (r key)) as [R|R].
      * reflexivity.
      * exfalso; apply R; symmetry; apply (proj1 B); congruence.
      * exfalso; apply L; symmetry; apply (proj2 B); congruence.
      * f_equal; exact (V k a A).
Qed.
Theorem unfold_fresh e :
  (forall i, In i (names e) -> known i) ->
  (forall i, free (fun _=>[]) e i -> local i=false) ->
  forall n (s:sub b n) p, val (instance l args e) s p=val (instance r args e) s p.
Proof.
  intros K D n s p. apply read_renamed; auto. intros i I. f_equal.
  apply fixed; [apply K; now apply free_in_names|now apply D].
Qed.
End Fresh.

Definition equivalent e f := forall n (s:sub b n) rho, val e s rho =ᵝ val f s rho.
Theorem congruent_template ren xs ys body : (forall k, equivalent (xs k) (ys k)) ->
  equivalent (instance ren xs body) (instance ren ys body).
Proof.
  intro H; induction body; intros n s r; cbn.
  - reflexivity.
  - apply H.
  - reflexivity.
  - transitivity (app (val (instance ren ys body1) s r) (val (instance ren xs body2) s r)).
    + apply app_cong_l,IHbody1.
    + apply app_cong_r,IHbody2.
  - apply λ_cong_r,IHbody.
Qed.

(** Merging the two classes of a discharged conversion is sound for every
    original-model environment. Unrelated exact-syntax ports stay distinct. *)
Definition merge (labels:nat->nat) a z i :=
  if Nat.eq_dec (labels i) (labels a) then labels z else labels i.
Theorem merge_sound (es:nat->expr) labels a z :
  (forall i j, labels i=labels j -> equivalent (es i) (es j)) ->
  equivalent (es a) (es z) ->
  forall i j, merge labels a z i=merge labels a z j -> equivalent (es i) (es j).
Proof.
  intros H AZ i j; unfold merge. destruct (Nat.eq_dec (labels i) (labels a)) as [I|I];
    destruct (Nat.eq_dec (labels j) (labels a)) as [J|J]; intro M; intros n s r.
  - apply H; congruence.
  - transitivity (val (es a) s r); [now apply H|].
    transitivity (val (es z) s r); [apply AZ|now apply H].
  - symmetry. transitivity (val (es a) s r); [now apply H|].
    transitivity (val (es z) s r); [apply AZ|apply H; congruence].
  - now apply H.
Qed.
End Meaning.

(** The source proof itself can cross an equivalence at its original
    classifier. The shared adapter is an annotated lambda, with no axioms. *)
Theorem transport {n} (G:Ctx nat n) (p A B:Term nat n) k :
  A =ᵝ B -> @typ nat RankSorts n G B (𝓤 k) ->
  @typ nat RankSorts n G p A -> @typ nat RankSorts n G p B.
Proof. intros; eapply typ_conv; eassumption. Qed.
Theorem transport_arrow {n} (G:Ctx nat n) (A B:Term nat n) i j :
  @typ nat RankSorts n G A (𝓤 i) -> @typ nat RankSorts n G B (𝓤 j) -> A =ᵝ B ->
  @typ nat RankSorts n G (lam A (var fzero)) (Sharing.arr A B).
Proof.
  intros HA HB E. unfold Sharing.arr. eapply typ_λ; [exact HA|].
  eapply transport with (A:=shift A); [apply rename_equiv; exact E| |exact (@typ_var nat RankSorts _ (cons G A) fzero)].
  exact (weakening RankSorts B (𝓤 j) A HB).
Qed.
Print Assumptions substitution_support.
Print Assumptions free_support.
Print Assumptions unfold_fresh.
Print Assumptions congruent_template.
Print Assumptions merge_sound.
Print Assumptions transport_arrow.
