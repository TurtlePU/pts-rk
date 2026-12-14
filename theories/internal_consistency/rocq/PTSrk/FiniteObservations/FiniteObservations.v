(** A finite graph observation of an original raw term. A lambda's interface
    lists the observations allowed at its bound variable. An application pays
    for one argument witness for each entry of its chosen interface. *)
From Stdlib Require Import List Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Reduction.
Import ListNotations.

#[local] Set Warnings "-register-all".
Inductive token := ground | arrow (domain : list token) (codomain : token).
Fixpoint mass (t : token) : nat :=
  match t with
  | ground => 1
  | arrow qs q => S (list_sum (map mass qs) + mass q)
  end.

Lemma mass_positive q : 0 < mass q.
Proof. destruct q; cbn; lia. Qed.

Definition environment n := Fin n -> token -> nat -> Prop.

Inductive payments (P : token -> nat -> Prop) : list token -> nat -> Prop :=
| pay_nil : payments P [] 0
| pay_cons q qs k ks : P q k -> payments P qs ks ->
    payments P (q :: qs) (k + ks).
Arguments pay_nil {P}.
Arguments pay_cons {P q qs k ks} _ _.

Lemma payments_map P Q qs k :
  (forall t c, P t c -> Q t c) -> payments P qs k -> payments Q qs k.
Proof. intros H L; induction L; constructor; auto. Qed.

Definition extend {n} (E : environment n) (qs : list token) : environment (S n) :=
  fin_match (fun q k => In q qs /\ k = mass q) E.

Section Selected.
Variable selected : nat.
Fixpoint observe {n} (M : Term nat n) : environment n -> token -> nat -> Prop :=
  match M with
  | 𝓤 r => fun _ q k => r = selected /\ q = ground /\ k = 1
  | Π _ _ => fun _ _ _ => False
  | var i => fun E => E i
  | lam _ b => fun E t k => match t with
      | ground => False
      | arrow qs q => exists h, k = mass t + h /\ observe b (extend E qs) q h
      end
  | app f u => fun E q k => exists qs h j,
      k = mass q + h + j /\ observe f E (arrow qs q) h /\ payments (observe u E) qs j
  end.

Lemma rename_observe {m} (M : Term nat m) : forall n (f : Fin m -> Fin n) E D,
  (forall i q k, E i q k <-> D (f i) q k) ->
  forall q k, observe M E q k <-> observe (rename f M) D q k.
Proof.
  induction M as [m r|m a IHa b IHb|m i|m a IHa b IHb|m f IHf u IHu];
    intros n s E D H q k; cbn; try reflexivity.
  - apply H.
  - destruct q as [|qs q]; [reflexivity|].
    assert (L : forall i q k, extend E qs i q k <-> extend D qs (weak s i) q k).
    { intros i q' k'; dependent elimination i; cbn; [reflexivity|apply H]. }
    setoid_rewrite (IHb _ (weak s) _ _ L q); reflexivity.
  - split; intros [qs [h [j [-> [F U]]]]]; exists qs,h,j.
    + repeat split; auto; [apply (proj1 (IHf _ s _ _ H _ _) )|eapply payments_map; [|exact U]].
      * exact F.
      * intros t c; apply (proj1 (IHu _ s _ _ H _ _)).
    + repeat split; auto; [apply (proj2 (IHf _ s _ _ H _ _) )|eapply payments_map; [|exact U]].
      * exact F.
      * intros t c; apply (proj2 (IHu _ s _ _ H _ _)).
Qed.

Lemma replace_observe {m} (M : Term nat m) : forall n (s : Fin m -> Term nat n) E D,
  (forall i q k, E i q k <-> observe (s i) D q k) ->
  forall q k, observe M E q k <-> observe (replace s M) D q k.
Proof.
  induction M as [m r|m a IHa b IHb|m i|m a IHa b IHb|m f IHf u IHu];
    intros n s E D H q k; cbn; try reflexivity.
  - apply H.
  - destruct q as [|qs q]; [reflexivity|].
    assert (L : forall i q k,
      extend E qs i q k <-> observe (transpose s i) (extend D qs) q k).
    { intros i q' k'; dependent elimination i; cbn; [reflexivity|].
      etransitivity; [apply H|]. apply rename_observe. reflexivity. }
    setoid_rewrite (IHb _ (transpose s) _ _ L q); reflexivity.
  - split; intros [qs [h [j [-> [F U]]]]]; exists qs,h,j.
    + repeat split; auto; [apply (proj1 (IHf _ s _ _ H _ _) )|eapply payments_map; [|exact U]].
      * exact F.
      * intros t c; apply (proj1 (IHu _ s _ _ H _ _)).
    + repeat split; auto; [apply (proj2 (IHf _ s _ _ H _ _) )|eapply payments_map; [|exact U]].
      * exact F.
      * intros t c; apply (proj2 (IHu _ s _ _ H _ _)).
Qed.

Definition funded {n} (E : environment n) :=
  forall i q k, E i q k -> mass q <= k.
Lemma extend_funded {n} (E : environment n) l :
  funded E -> funded (extend E l).
Proof.
  intros H i q k; dependent elimination i; cbn.
  - intros [_ ->]; lia.
  - apply H.
Qed.

Lemma observation_funded {n} (M : Term nat n) E q k :
  funded E -> observe M E q k -> mass q <= k.
Proof.
  destruct M; cbn; intros H V; try contradiction.
  - destruct V as [_ [-> ->]]; reflexivity.
  - eapply H; eauto.
  - destruct q; [contradiction|destruct V as [? [-> _]]; lia].
  - destruct V as [? [? [? [-> _]]]]; lia.
Qed.

Lemma pay_append P xs ys h j :
  payments P xs h -> payments P ys j -> payments P (xs ++ ys) (h + j).
Proof.
  intros A B; induction A; simpl; auto.
  rewrite <- PeanoNat.Nat.add_assoc; constructor; auto.
Qed.

(** A traversal records the observations it takes from the substituted
    argument. Its rebuilt proof works with any interface containing them. *)
Definition collected (P : token -> nat -> Prop)
  (R : list token -> nat -> Prop) (k : nat) :=
  exists qs j h, payments P qs j /\
    (forall l, incl qs l -> R l h) /\ h + j <= 2*k.

Lemma collect_two P R T Z a b overhead :
  collected P R a -> collected P T b ->
  (forall l h j, R l h -> T l j -> Z l (overhead + h + j)) ->
  collected P Z (overhead + a + b).
Proof.
  intros [xs [cx [hx [X [HX Ax]]]]] [ys [cy [hy [Y [HY Ay]]]]] merge.
  exists (xs++ys),(cx+cy),(overhead+hx+hy); repeat split.
  - now apply pay_append.
  - intros l I; apply merge.
    + apply HX; intros t It; apply I, in_or_app; auto.
    + apply HY; intros t It; apply I, in_or_app; auto.
  - lia.
Qed.

Lemma collect_payments P U (V : list token -> token -> nat -> Prop) qs k :
  (forall t c, U t c -> collected P (fun l => V l t) c) ->
  payments U qs k -> collected P (fun l => payments (V l) qs) k.
Proof.
  intros H A; induction A.
  - exists [],0,0; repeat split; auto using pay_nil.
  - apply (collect_two P _ _ _ k ks 0 (H _ _ H0) IHA).
    intros; constructor; assumption.
Qed.

Lemma collect_observation {m} (M : Term nat m) P :
 forall (E : environment m) (F : list token -> environment m),
 (forall i t c, E i t c -> collected P (fun l => F l i t) c) ->
 forall t c, observe M E t c -> collected P (fun l => observe M (F l) t) c.
Proof.
  induction M as [m r|m a IHa b IHb|m i|m a IHa b IHb|m f IHf u IHu];
    intros E F H t c V; cbn in *; try contradiction.
  - destruct V as [-> [-> ->]]. exists [],0,1; repeat split; auto using pay_nil; try lia; intros; intuition.
  - apply H; exact V.
  - destruct t as [|xs t]; [contradiction|]. destruct V as [h [-> B]].
    assert (L : forall i t c, extend E xs i t c ->
      collected P (fun l => extend (F l) xs i t) c).
    { intros i q k; dependent elimination i; cbn.
      - intros [I ->]. exists [],0,(mass q); repeat split; auto using pay_nil; try lia; intros; intuition.
      - apply H. }
    destruct (IHb _ _ L _ _ B) as [qs [j [h' [A [K W]]]]].
    exists qs,j,(mass (arrow xs t)+h'); repeat split; auto; [intros; exists h'; auto|lia].
  - destruct V as [xs [h [j [-> [B A]]]]].
    eapply (collect_two P _ _ _ h j (mass t) (IHf _ _ H _ _ B)
      (collect_payments _ _ _ xs j (IHu _ _ H) A)).
    intros l h' j' B' A'; exists xs,h',j'; auto.
Qed.

Definition put {n} (U : token -> nat -> Prop) (E : environment n) :
  environment (S n) := fin_match U E.

Lemma contraction_observation {n} (b : Term nat (S n)) (u : Term nat n) E t k :
  observe (subst b u) E t k <-> observe b (put (observe u E) E) t k.
Proof.
  symmetry. apply replace_observe.
  intros i q c; dependent elimination i; reflexivity.
Qed.

Lemma pay_mass {n} (u : Term nat n) E qs j :
  funded E -> payments (observe u E) qs j -> list_sum (map mass qs) <= j.
Proof.
  intros H A; induction A; simpl; [lia|].
  pose proof (observation_funded _ _ _ _ H H0); lia.
Qed.

Theorem expand_beta {n} (ann : Term nat n) b u E t k :
  funded E -> observe (subst b u) E t k ->
  exists j, observe (app (lam ann b) u) E t j /\ j <= 6*k + 1.
Proof.
  intros Pos V; apply contraction_observation in V.
  assert (L : forall i q c, put (observe u E) E i q c ->
    collected (observe u E) (fun l => extend E l i q) c).
  { intros i q c; dependent elimination i; cbn.
    - intro U; pose proof (observation_funded u E q c Pos U).
      exists [q],(c+0),(mass q); split; [|split].
      + constructor; auto using pay_nil.
      + intros l I; split; [apply I; now left|reflexivity].
      + lia.
    - intro U; exists [],0,c; repeat split; auto using pay_nil; lia. }
  destruct (collect_observation b _ _ _ L _ _ V) as [qs [j [h [A [B C]]]]].
  pose proof (pay_mass _ _ _ _ Pos A).
  pose proof (observation_funded (subst b u) E t k Pos (proj2 (contraction_observation b u E t k) V)).
  exists (mass t + (mass (arrow qs t)+h) + j); split; [|cbn; lia].
  exists qs,(mass (arrow qs t)+h),j; repeat split; auto. exists h; auto using incl_refl.
Qed.

Lemma pay_member P qs h t :
  payments P qs h -> In t qs -> exists k, P t k /\ k <= h.
Proof.
  intros A; induction A; cbn; [tauto|].
  intros [<-|I]; [exists k; auto with arith|].
  destruct (IHA I) as [c [C Bound]]; exists c; split; auto; lia.
Qed.

Definition within (P : nat -> Prop) (bound : nat) :=
  exists h, P h /\ h <= bound.

Lemma pay_within (f : nat -> nat) P Q qs k :
  (forall a b, f a + f b <= f (a+b)) ->
  (forall t c, P t c -> within (Q t) (f c)) ->
  payments P qs k -> within (payments Q qs) (f k).
Proof.
  intros add H A; induction A.
  - exists 0; auto using pay_nil with arith.
  - destruct (H _ _ H0) as [j [J B]], IHA as [h [D C]].
    exists (j+h); split; [now constructor|specialize (add k ks); lia].
Qed.

Lemma resize {m} (M : Term nat m) d :
 forall (E F : environment m),
 (forall i q k, E i q k -> within (F i q) (S d*k)) ->
 forall q k, observe M E q k -> within (observe M F q) (S d*k).
Proof.
  induction M as [m r|m a IHa b IHb|m i|m a IHa b IHb|m f IHf u IHu];
    intros E F H t c V; cbn in V |- *; try contradiction.
  - destruct V as [-> [-> ->]]; exists 1; repeat split; lia.
  - apply H; exact V.
  - destruct t as [|xs t]; [contradiction|]. destruct V as [h [-> V]].
    assert (L : forall i q k, extend E xs i q k ->
      within (extend F xs i q) (S d*k)).
    { intros i q k; dependent elimination i; cbn.
      - intros [I ->]; exists (mass q); repeat split; auto; lia.
      - apply H. }
    destruct (IHb _ _ L _ _ V) as [j [J B]].
    exists (mass (arrow xs t)+j); split; [exists j; auto|nia].
  - destruct V as [xs [h [j [-> [Fh Uj]]]]].
    destruct (IHf _ _ H _ _ Fh) as [h' [Vh Bh]].
    destruct (pay_within (fun c => S d*c) _ _ _ _
      ltac:(intros a b; cbv beta; nia) (IHu _ _ H) Uj) as [j' [Vj Bj]].
    exists (mass t+h'+j'); split; [exists xs,h',j'; auto|nia].
Qed.

Theorem contract_beta {n} (ann : Term nat n) b u E t k :
  observe (app (lam ann b) u) E t k ->
  within (observe (subst b u) E t) (k*k).
Proof.
  intros [xs [h [j [-> [[a [-> B]] A]]]]].
  assert (L : forall i q c, extend E xs i q c ->
    within (put (observe u E) E i q) (S j*c)).
  { intros i q c; dependent elimination i; cbn.
    - intros [I ->]; destruct (pay_member _ _ _ _ A I) as [k [W K]];
        exists k; split; [exact W|pose proof (mass_positive q); nia].
    - intro W; exists c; split; auto; nia. }
  destruct (resize b j _ _ L _ _ B) as [v [V Bound]].
  exists v; split; [now apply contraction_observation|nia].
Qed.

Definition transport {n} (M N : Term nat n) :=
  forall E t k, funded E -> observe M E t k -> within (observe N E t) (8*k*k).

Lemma transport_refl {n} (M : Term nat n) : transport M M.
Proof. intros E t k P V; exists k; split; auto; nia. Qed.

Lemma under_lam {n} (ann ann' : Term nat n) b b' :
  transport b b' -> transport (lam ann b) (lam ann' b').
Proof.
  intros T E [|xs t] k P V; [contradiction|].
  destruct V as [j [-> V]].
  destruct (T _ _ _ (extend_funded _ xs P) V) as [j' [V' B]].
  exists (mass (arrow xs t)+j'); split; [exists j'; auto|nia].
Qed.

Lemma under_app {n} (f f' u u' : Term nat n) :
  transport f f' -> transport u u' -> transport (app f u) (app f' u').
Proof.
  intros F U E t k P [xs [h [j [-> [Fh Uj]]]]].
  destruct (F _ _ _ P Fh) as [h' [Vh Bh]].
  destruct (pay_within (fun k => 8*k*k) _ _ _ _
    ltac:(intros a b; cbv beta; nia) (fun t c => U E t c P) Uj) as [j' [Vj Bj]].
  exists (mass t+h'+j'); split; [exists xs,h',j'; auto|nia].
Qed.

Theorem raw_step {n} (M N : Term nat n) :
  step _ _ M N -> transport M N /\ transport N M.
Proof.
  induction 1; try destruct IHstep as [F B].
  - split; intros E t k P [].
  - split; intros E t k P [].
  - split; apply under_lam, transport_refl.
  - split; apply under_lam; assumption.
  - split; apply under_app; auto using transport_refl.
  - split; apply under_app; auto using transport_refl.
  - split; intros E q k P V.
    + destruct (contract_beta _ _ _ _ _ _ V) as [j [J B]].
      exists j; split; auto; nia.
    + pose proof (observation_funded _ _ _ _ P V) as Hk.
      destruct (expand_beta T f t _ _ _ P V) as [j [J B]].
      exists j; split; auto; pose proof (mass_positive q); nia.
Qed.
End Selected.

Print Assumptions raw_step.
