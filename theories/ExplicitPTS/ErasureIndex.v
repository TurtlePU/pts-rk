From Stdlib Require Import List Arith.PeanoNat Lia.
From PTSrk.PTS Require Import -(notations) Syntax.
From PTSrk.ExplicitPTS Require Import Paths Judgment Demands ClosedTarget Projection Intervals.
Import ListNotations.

(** First pass: each retained token belongs to exactly one component.
    The subject of a cast remains in the current component. Its target
    starts a separate array, including its own nested cast targets. *)
Fixpoint component_lengths {n} (e : explicit n) : nat * nat :=
  match e with
  | variable _ | universe _ => (1,0)
  | product a b | abstraction a _ b | application _ _ a b =>
      let '(l,x) := component_lengths a in let '(r,y) := component_lengths b in
      (S (l+r),x+y)
  | cast a b _ => let '(l,x) := component_lengths a in let '(r,y) := component_lengths b in
      (l,x+r+y)
  end.

Lemma main_length {n} (e : explicit n) :
  fst (component_lengths e) = tokens (erase e).
Proof.
  induction e; cbn [component_lengths erase tokens];
    repeat match goal with |- context[component_lengths ?x] => destruct (component_lengths x) eqn:? end;
    simpl in *; lia.
Qed.

Lemma index_space {n} (e : explicit n) :
  fst (component_lengths e) + snd (component_lengths e) <= words e.
Proof.
  induction e; cbn [component_lengths words];
    repeat match goal with |- context[component_lengths ?x] => destruct (component_lengths x) eqn:? end;
    simpl in *; try lia; destruct c; simpl; lia.
Qed.

(** The second pass receives two base addresses, one for the main array
    and one for the concatenation of the other components. For a cast
    target, its main and auxiliary arrays go in the latter region. *)
Inductive location := here | left_of (p : location) | right_of (p : location).
Definition interval := (nat * nat)%type. (* start and token count *)
Fixpoint address {n} (e : explicit n) (base spare : nat) (p : location) : option interval :=
  let descend := fun {n m} (a : explicit n) (b : explicit m) (cut : bool) =>
    let '(l,x) := component_lengths a in let '(r,_) := component_lengths b in
    match p with
    | here => Some (base, if cut then l else S (l+r))
    | left_of q => address a (if cut then base else S base) spare q
    | right_of q => if cut then address b (spare+x) (spare+x+r) q
                    else address b (S base+l) (spare+x) q end in
  match e with
  | variable _ | universe _ => match p with here => Some (base,1) | _ => None end
  | product a b | abstraction a _ b | application _ _ a b => descend a b false
  | cast a b _ => descend a b true
  end.

Definition body_tokens {n} (e : explicit n) := prefix (prefix_tree (erase e)).
Fixpoint auxiliary {n} (e : explicit n) : list token :=
  match e with
  | variable _ | universe _ => []
  | product a b | abstraction a _ b | application _ _ a b => auxiliary a ++ auxiliary b
  | cast a b _ => auxiliary a ++ body_tokens b ++ auxiliary b end.

Lemma body_length {n} (e : explicit n) : length (body_tokens e) = fst (component_lengths e).
Proof. unfold body_tokens; rewrite prefix_length, prefix_size, main_length; reflexivity. Qed.

Lemma aux_length {n} (e : explicit n) : length (auxiliary e) = snd (component_lengths e).
Proof.
  induction e; cbn [component_lengths auxiliary]; rewrite ?length_app, ?length_app, ?body_length;
    repeat match goal with |- context[component_lengths ?x] => destruct (component_lengths x) eqn:? end;
    simpl in *; lia.
Qed.

Fixpoint contents {n} (e : explicit n) (p : location) : option (list token) :=
  match p with
  | here => Some (body_tokens e)
  | left_of q => match e with
    | product a _ | abstraction a _ _ | application _ _ a _ | cast a _ _ => contents a q
    | _ => None end
  | right_of q => match e with
    | product _ b | abstraction _ _ b | application _ _ _ b | cast _ b _ => contents b q
    | _ => None end end.

Definition located (mem data : list token) start :=
  exists before after, mem = before ++ data ++ after /\ length before = start.

Lemma locate_refl x : located x x 0.
Proof. exists [], []; simpl; rewrite app_nil_r; auto. Qed.

Lemma locate_cons mem head data start :
  located mem (head::data) start -> located mem data (S start).
Proof.
  intros [a [b [-> <-]]]; exists (a++[head]), b; rewrite length_app, <- app_assoc; simpl; auto with arith.
Qed.

Lemma locate_pair mem a b start : located mem (a++b) start ->
  located mem a start /\ located mem b (start + length a).
Proof.
  intros [pre [post [-> <-]]]; split.
  - exists pre, (b++post); rewrite <- !app_assoc; auto.
  - exists (pre++a), post; rewrite length_app, <- !app_assoc; auto.
Qed.

Lemma binary_locations {n m} (a : explicit n) (b : explicit m) mem base spare head :
  located mem (head :: body_tokens a ++ body_tokens b) base ->
  located mem (auxiliary a ++ auxiliary b) spare ->
  located mem (body_tokens a) (S base) /\ located mem (auxiliary a) spare /\
  located mem (body_tokens b) (S base + fst (component_lengths a)) /\
  located mem (auxiliary b) (spare + snd (component_lengths a)).
Proof.
  intros H K; apply locate_cons, locate_pair in H; apply locate_pair in K.
  rewrite body_length in H; rewrite aux_length in K; tauto.
Qed.

Lemma address_spec {n} (e : explicit n) : forall mem base spare p,
  located mem (body_tokens e) base -> located mem (auxiliary e) spare ->
  match address e base spare p, contents e p with
  | Some (s,l), Some data => located mem data s /\ length data = l
  | None,None => True | _,_ => False end.
Proof.
  induction e; intros mem base spare p M A.
  all: destruct p; cbn [address contents]; try exact I;
    try solve [split; [exact M|reflexivity]].
  all: try solve [
    match type of M with located _ (body_tokens ?e) _ =>
      pose proof (body_length e) as L; cbn [component_lengths] in L end;
    repeat match goal with |- context[component_lengths ?a] => destruct (component_lengths a) eqn:? end;
    simpl in *; auto].
  all: try solve [
    match goal with
    | a : explicit _, b : explicit _ |- _ =>
      let H := fresh in
      assert (H := binary_locations a b mem base spare _ M A);
      destruct H as [LA [XA [LB XB]]];
      destruct (component_lengths a), (component_lengths b); cbn in *;
      first [apply IHe1; assumption | apply IHe2; assumption]
    end].
  all: cbn [auxiliary] in A; apply locate_pair in A as [X Y];
    apply locate_pair in Y as [B Z]; rewrite aux_length in B,Z; rewrite body_length in Z;
    destruct (component_lengths e1), (component_lengths e2); cbn in *;
    first [apply IHe1; assumption | apply IHe2; assumption].
Qed.

Theorem indexed_erasure {n} (e : explicit n) p :
  let main := body_tokens e in let mem := main ++ auxiliary e in
  match address e 0 (length main) p, contents e p with
  | Some (s,l), Some data => firstn l (skipn s mem) = data
  | None,None => True | _,_ => False end.
Proof.
  cbv zeta; destruct (locate_pair _ _ _ _ (locate_refl (body_tokens e ++ auxiliary e))) as [M A].
  pose proof (address_spec _ _ _ _ p M A) as H; simpl Nat.add in H.
  destruct (address e 0 (length (body_tokens e)) p) as [[s l]|], (contents e p) as [data|]; auto.
  destruct H as [[pre [post [E <-]]] <-]; rewrite E, skipn_app, skipn_all, Nat.sub_diag; simpl.
  rewrite firstn_app, firstn_all, Nat.sub_diag; simpl; apply app_nil_r.
Qed.
