From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Paths TheoremFile ClosedTarget MarkedCursor CompactMachine
  CompactRefinement CompactScope Framing RAMInput.
Import ListNotations.

(** The backward pass decodes the record stream directly. Stack entries
    contain one kind and a pointer. No unary Fin or renamed statement is
    constructed by this parser. *)
Inductive item := ordinary (t : tree) | term_item (c : CompactMachine.code)
  | trail_item (p : prepared_path) | arrows_item (xs : list (nat*tree))
  | library_item (f : CompactMachine.library).
Definition push_item t s : option (list item) := match t,s with
  | rSort r,_ => Some (ordinary (rank r)::s)
  | rVar k,_ => Some (ordinary (index k)::s) | rGlobal j,_ => Some (ordinary (symbol j)::s)
  | rPi,ordinary a::ordinary b::rest => Some (ordinary (ClosedTarget.node prod_tag a b)::rest)
  | rLam,ordinary a::ordinary b::rest => Some (ordinary (ClosedTarget.node lam_tag a b)::rest)
  | rApp,ordinary a::ordinary b::rest => Some (ordinary (ClosedTarget.node app_tag a b)::rest)
  | eVar k,_ => Some (term_item (occurrence (index k))::s)
  | eGlobal j,_ => Some (term_item (occurrence (symbol j))::s)
  | eSort r,_ => Some (term_item (sort_code r)::s)
  | eUse i,term_item a::rest => Some (term_item (use_code i a)::rest)
  | ePi,term_item a::term_item b::rest => Some (term_item (product_code a b)::rest)
  | eLam,term_item a::ordinary B::term_item b::rest => Some (term_item (lambda_code a B b)::rest)
  | eApp,ordinary A::ordinary B::term_item f::term_item a::rest => Some (term_item (application_code A B f a)::rest)
  | eCast,term_item t::term_item d::trail_item l::trail_item r::rest => Some (term_item (cast_code t d l r)::rest)
  | Framing.path,ordinary u::arrows_item xs::rest => Some (trail_item (u,xs)::rest)
  | done,_ => Some (arrows_item []::s)
  | step p,ordinary u::arrows_item xs::rest => Some (arrows_item ((p,u)::xs)::rest)
  | emptyFile,_ => Some (library_item empty_lib::s)
  | Framing.entry,library_item f::term_item c::ordinary T::rest => Some (library_item (next_entry f c T)::rest)
  | _,_ => None end.
Definition item_step ot s := match ot,s with Some t,Some s => push_item t s | _,_ => None end.
Definition parse f := match fold_right item_step (Some []) (map Framing.code f) with
  | Some [library_item v] => Some v | _ => None end.

Fixpoint raw_node (t : tree) : RAMInput.node := match t with
  | rank r => leaf (rSort r) | index k => leaf (rVar k) | symbol j => leaf (rGlobal j)
  | ClosedTarget.node o a b => binary (match o with prod_tag => rPi | lam_tag => rLam | app_tag => rApp end)
    (raw_node a) (raw_node b) end.
Fixpoint arrows_node (xs : list (nat*tree)) := match xs with [] => leaf done
  | (p,t)::ts => binary (step p) (raw_node t) (arrows_node ts) end.
Definition trail_node (p : prepared_path) := binary Framing.path (raw_node (fst p)) (arrows_node (snd p)).
Fixpoint proof_node c := match c with
  | occurrence (index k) => leaf (eVar k) | occurrence (symbol j) => leaf (eGlobal j)
  | occurrence _ => leaf (eSort 0) | sort_code r => leaf (eSort r)
  | product_code a b => binary ePi (proof_node a) (proof_node b)
  | lambda_code a B b => ternary eLam (proof_node a) (raw_node B) (proof_node b)
  | application_code A B f a => quaternary eApp (raw_node A) (raw_node B) (proof_node f) (proof_node a)
  | cast_code t d l r => quaternary eCast (proof_node t) (proof_node d) (trail_node l) (trail_node r)
  | use_code i a => unary (eUse i) (proof_node a) end.
Fixpoint library_node f := match f with empty_lib => leaf emptyFile | next_entry p c T =>
  ternary Framing.entry (library_node p) (proof_node c) (raw_node T) end.
Definition item_node it := match it with
  | ordinary t => raw_node t | term_item c => proof_node c | trail_item p => trail_node p
  | arrows_item xs => arrows_node xs | library_item f => library_node f end.
Definition spelled s := fold_right (fun it => spell (item_node it)) [] s.
Lemma push_spells t s out : push_item t s = Some out -> spelled out = Some t :: spelled s.
Proof.
  destruct t; cbn [push_item];
    repeat match goal with
    | |- context[match ?s with nil => _ | _ :: _ => _ end] => destruct s; try discriminate
    | |- context[match ?x with ordinary _ => _ | _ => _ end] => destruct x; try discriminate
    end; intros H; inversion H; try reflexivity.
Qed.
Lemma accumulated xs : forall out, fold_right item_step (Some []) xs = Some out -> spelled out = xs.
Proof.
  induction xs as [|[t|] xs IH]; intros out H; cbn [fold_right item_step] in H.
  - inversion H; reflexivity.
  - destruct (fold_right item_step (Some []) xs) as [s|] eqn:E; try discriminate.
    rewrite (push_spells _ _ _ H); f_equal; apply IH; reflexivity.
  - discriminate.
Qed.
Lemma parse_spells xs f : parse xs = Some f -> map Framing.code xs = spell (library_node f) [].
Proof.
  unfold parse; destruct (fold_right item_step (Some []) (map _ xs)) as [s|] eqn:E; try discriminate.
  destruct s as [|[t|c|p|as_|v] [|it rest]]; try discriminate; intros K; injection K as <-.
  symmetry; exact (accumulated _ _ E).
Qed.

Definition prepends (x : item) := forall tail,
  fold_right item_step (Some []) (spell (item_node x) tail) =
  option_map (cons x) (fold_right item_step (Some []) tail).
Lemma read_raw t : prepends (ordinary t).
Proof.
  induction t; unfold prepends in *; intros tail; cbn [item_node] in *; destruct o || idtac;
    cbn [raw_node spell fold_right]; rewrite ?IHt1, ?IHt2; destruct (fold_right _ _ tail); reflexivity.
Qed.
Lemma read_arrows xs : prepends (arrows_item xs).
Proof.
  induction xs as [|[p t] xs IH]; unfold prepends, item_node in *; intro tail; cbn [arrows_node spell fold_right].
  - destruct (fold_right _ _ tail); reflexivity.
  - rewrite (read_raw t), IH; destruct (fold_right _ _ tail); reflexivity.
Qed.
Lemma read_trail p : prepends (trail_item p).
Proof.
  destruct p as [t xs]; unfold prepends, item_node, trail_node; intro tail; cbn [spell fold_right fst snd].
  rewrite (read_raw t), (read_arrows xs); destruct (fold_right _ _ tail); reflexivity.
Qed.
Lemma read_code c : forall g h, scoped_code g h c = true -> prepends (term_item c).
Proof.
  induction c; cbn [scoped_code]; intros g h H; repeat rewrite andb_true_iff in H;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    unfold prepends; intro tail; cbn [item_node proof_node spell fold_right].
  all: try solve [destruct name; cbn [scoped_name] in *; try discriminate; cbn [spell fold_right]; destruct (fold_right _ _ tail); reflexivity].
  all: try solve [destruct (fold_right _ _ tail); reflexivity].
  all: repeat match goal with
    | IH : forall _ _, _, X : scoped_code ?g ?h ?c = true |- _ =>
      specialize (IH g h X); unfold prepends, item_node in IH
    end.
  all: repeat first [rewrite IHc1|rewrite IHc2|rewrite IHc|match goal with |- context[spell (raw_node ?t) _] => rewrite (read_raw t) end|match goal with |- context[spell (trail_node ?t) _] => rewrite (read_trail t) end];
    destruct (fold_right _ _ tail); reflexivity.
Qed.
Lemma read_library f : scoped_file f = true -> prepends (library_item f).
Proof.
  induction f; cbn [scoped_file]; intro H; unfold prepends; intro tail; cbn [item_node library_node spell fold_right].
  - destruct (fold_right _ _ tail); reflexivity.
  - repeat rewrite andb_true_iff in H; destruct H as [[P C] T].
    rewrite (IHf P), (read_code _ _ _ C), (read_raw statement); destruct (fold_right _ _ tail); reflexivity.
Qed.

Definition represents xs f := (exists stop, parses Framing.library 0 xs stop []) /\
  map Framing.code xs = spell (library_node f) [].
Definition raw_check xs := if framed Framing.library xs then
  match parse xs with Some f => CompactScope.check f | None => false end else false.
Theorem raw_check_exact xs : raw_check xs = true <->
  exists g (F : file g), represents xs (encode_file F) /\ checked_file F.
Proof.
  unfold raw_check, represents; split.
  - destruct (framed _ _) eqn:E; [|discriminate]; destruct (parse xs) as [f|] eqn:P; [|discriminate].
    intros K; apply word_file_check in K as [g [F [<- V]]]; exists g,F.
    split; auto; split; [now apply framing_exact|now apply parse_spells].
  - intros [g [F [[E W] V]]]; apply framing_exact in E; rewrite E.
    unfold parse; rewrite W,(read_library _ (encoded_scope F)); apply word_file_check; eauto.
Qed.

Fixpoint nodes x := match x with leaf _ => 1 | unary _ a => S (nodes a)
  | binary _ a b => S (nodes a + nodes b) | ternary _ a b c => S (nodes a+nodes b+nodes c)
  | quaternary _ a b c d => S (nodes a+nodes b+nodes c+nodes d) end.
Lemma spelled_length x : forall tail, length (spell x tail) = nodes x + length tail.
Proof. induction x; simpl; intros; rewrite ?IHx, ?IHx1, ?IHx2, ?IHx3, ?IHx4; lia. Qed.
Lemma raw_length t : nodes (raw_node t) = size t.
Proof. induction t; cbn [raw_node nodes size]; congruence. Qed.
Lemma arrows_length xs : nodes (arrows_node xs) = work_arrows xs.
Proof. induction xs as [|[p t] xs IH]; cbn [arrows_node work_arrows fold_right snd nodes]; rewrite ?raw_length,?IH; reflexivity. Qed.
Lemma path_length x : nodes (trail_node x) = S (path_cost x).
Proof. destruct x; unfold trail_node, path_cost; cbn [nodes]; rewrite raw_length,arrows_length; reflexivity. Qed.
Lemma proof_length c : length_code c <= nodes (proof_node c).
Proof.
  induction c; cbn [length_code proof_node nodes]; rewrite ?raw_length, ?path_length; try lia; destruct name; reflexivity.
Qed.
Lemma file_length f : words f <= nodes (library_node f).
Proof. induction f; cbn [words library_node nodes]; [lia|rewrite raw_length; pose proof (proof_length proof); lia]. Qed.
Theorem parse_storage xs f : parse xs = Some f -> words f <= length xs.
Proof.
  intro H; apply parse_spells in H; apply (f_equal (@length _)) in H; rewrite length_map, spelled_length in H.
  pose proof (file_length f); simpl in *; lia.
Qed.
