From Stdlib Require Import Arith.PeanoNat List Bool Lia.
Import ListNotations.

(** Ordered fields in the paper's prefix representation. Absolute end
    offsets are exclusive. Numeric payloads are ordinary machine words.
    Arrows carry a redex position and a new ordinary term. *)
Inductive kind := raw | term | trail | arrows | ctx | claim | library.
Inductive tag :=
| rSort (rank : nat) | rVar (index : nat) | rGlobal (name : nat)
| rPi | rLam | rApp
| eSort (rank : nat) | eVar (index : nat) | eGlobal (name : nat)
| ePi | eLam | eApp | eCast | eUse (name : nat)
| path | done | step (position : nat)
| cEmpty | cExtend | judgment | emptyFile | entry.
Definition layout (t : tag) : kind * list kind :=
  match t with
  | rSort _ | rVar _ | rGlobal _ => (raw,[])
  | rPi | rLam | rApp => (raw,[raw;raw])
  | eSort _ | eVar _ | eGlobal _ => (term,[])
  | ePi => (term,[term;term]) | eLam => (term,[term;raw;term])
  | eApp => (term,[raw;raw;term;term]) | eCast => (term,[term;term;trail;trail])
  | eUse _ => (term,[term])
  | path => (trail,[raw;arrows]) | done => (arrows,[]) | step _ => (arrows,[raw;arrows])
  | cEmpty => (ctx,[]) | cExtend => (ctx,[ctx;term])
  | judgment => (claim,[ctx;term;raw])
  | emptyFile => (library,[]) | entry => (library,[library;term;raw]) end.

Definition kind_eq (a b : kind) : {a=b}+{a<>b}.
Proof. decide equality. Defined.

Record record := Cell { code : option tag; limit : nat }.
Inductive task := want (k : kind) | close (end_at : nat).
Definition fields t end_at := map want (snd (layout t)) ++ [close end_at].

(** A canonical parse consumes a nonempty rooted tree, followed by its
    untouched suffix. Each list of child trees consumes adjacent slices.
    A wrong tag, kind, or endpoint has no such parse. *)
Inductive parses : kind -> nat -> list record -> nat -> list record -> Prop :=
| parse_node k pos t stop xs ys :
    fst (layout t) = k ->
    parse_children (snd (layout t)) (S pos) xs stop ys ->
    parses k pos (Cell (Some t) stop :: xs) stop ys
with parse_children : list kind -> nat -> list record -> nat -> list record -> Prop :=
| parse_empty pos xs : parse_children [] pos xs pos xs
| parse_cons k ks pos xs mid ys stop zs :
    parses k pos xs mid ys -> parse_children ks mid ys stop zs ->
    parse_children (k::ks) pos xs stop zs.

(** The step relation leaves the word cursor untouched at closing frames.
    The two kinds of step are precisely one token read and one end check. *)
Inductive runs : list task -> nat -> list record -> Prop :=
| finished pos : runs [] pos []
| closed pos xs todo : runs todo pos xs -> runs (close pos :: todo) pos xs
| opened pos xs todo t stop : runs (fields t stop ++ todo) (S pos) xs ->
    runs (want (fst (layout t)) :: todo) pos (Cell (Some t) stop :: xs).

Scheme parse_tree_ind := Induction for parses Sort Prop
with parse_forest_ind := Induction for parse_children Sort Prop.
Combined Scheme parse_ind from parse_tree_ind, parse_forest_ind.

Lemma parsed_run :
 (forall k pos xs stop ys, parses k pos xs stop ys ->
    forall tail, runs tail stop ys -> runs (want k::tail) pos xs) /\
 (forall ks pos xs stop ys, parse_children ks pos xs stop ys ->
    forall tail, runs tail stop ys -> runs (map want ks ++ tail) pos xs).
Proof.
  apply parse_ind; intros.
  - subst k; constructor; unfold fields; rewrite <-app_assoc; simpl; auto using closed.
  - simpl; auto.
  - simpl; auto.
Qed.

Fixpoint meaning todo pos xs : Prop :=
  match todo with
  | [] => xs = []
  | close last :: tail => pos = last /\ meaning tail pos xs
  | want k :: tail => exists stop ys, parses k pos xs stop ys /\ meaning tail stop ys
  end.

Lemma children_meaning ks : forall tail pos xs, meaning (map want ks ++ tail) pos xs ->
  exists stop ys, parse_children ks pos xs stop ys /\ meaning tail stop ys.
Proof.
  induction ks; simpl; intros tail pos xs H; [eauto using parse_empty|].
  destruct H as [mid [zs [P R]]]; destruct (IHks _ _ _ R) as [stop [ys [Q E]]].
  eauto 7 using parse_cons.
Qed.

Lemma run_meaning todo pos xs : runs todo pos xs -> meaning todo pos xs.
Proof.
  induction 1; simpl; auto.
  unfold fields in IHruns; rewrite <-app_assoc in IHruns.
  destruct (children_meaning _ _ _ _ IHruns) as [last [ys [P [-> K]]]].
  eauto using parse_node.
Qed.

(** The executable loop inspects the top stack frame, reading a record
    only for [want]. It cannot recurse more than twice per physical token
    plus the final empty-stack test. *)
Fixpoint scan fuel todo pos xs :=
  match fuel with 0 => false | S k =>
    match todo,xs with
    | [],[] => true
    | close last::tail,_ => (pos =? last) && scan k tail pos xs
    | want ty::tail, Cell (Some t) last::rest =>
        if kind_eq (fst (layout t)) ty then scan k (fields t last ++ tail) (S pos) rest
        else false
    | _,_ => false end end.

Lemma scan_sound fuel : forall todo pos xs, scan fuel todo pos xs = true -> runs todo pos xs.
Proof.
  induction fuel; [discriminate|]; intros [|[ty|last] tail] pos xs H.
  - destruct xs; [constructor|discriminate].
  - destruct xs as [|[[t|] stop] rest]; try discriminate.
    cbn [scan] in H; destruct (kind_eq (fst (layout t)) ty); try discriminate; subst.
    constructor; now apply IHfuel.
  - cbn [scan] in H; apply andb_true_iff in H as [E R]; apply Nat.eqb_eq in E; subst.
    constructor; now apply IHfuel.
Qed.

Definition closings := fold_right (fun frame n => match frame with close _ => S n | _ => n end) 0.
Lemma closings_fields t stop tail :
  closings (fields t stop ++ tail) = S (closings tail).
Proof. destruct t; reflexivity. Qed.

Lemma scan_complete todo pos xs : runs todo pos xs ->
  forall fuel, 2 * length xs + closings todo < fuel -> scan fuel todo pos xs = true.
Proof.
  induction 1; intros [|fuel] F; try lia; cbn [scan]; auto.
  - rewrite Nat.eqb_refl; simpl; apply IHruns; cbn [closings fold_right] in F; lia.
  - destruct (kind_eq _ _); [apply IHruns | congruence].
    rewrite closings_fields; simpl in F; lia.
Qed.

Definition framed k xs := scan (S (2 * length xs)) [want k] 0 xs.
Theorem framing_exact k xs : framed k xs = true <-> exists stop, parses k 0 xs stop [].
Proof.
  split.
  - intros H; apply scan_sound, run_meaning in H; destruct H as [stop [ys [P ->]]]; eauto.
  - intros [stop P]; unfold framed; apply scan_complete.
    + destruct parsed_run as [R _]; exact (R _ _ _ _ _ P [] (finished stop)).
    + cbn [closings fold_right]; lia.
Qed.

(** Even a malformed tag can push at most four ordered fields and a close.
    This is also the bound on list-cell writes in one transition. *)
Lemma bounded_push t stop : length (fields t stop) <= 5.
Proof. destruct t; simpl; lia. Qed.
