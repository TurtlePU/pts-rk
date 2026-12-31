From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget MarkedCursor CompactMachine CompactViews CompactScope CompactRefinement
  CompactRecords Framing TheoremFile.

(** Count work directly while running the front end. A framing transition
    reads one record or checks one close. Its bounded push uses at most
    five fixed-size frames. The backwards pass uses one frame per record
    and allocates at most one fixed-size tagged syntax block there. *)
Fixpoint frame_loop fuel todo pos xs : bool * nat :=
  match fuel with 0 => (false,0) | S k => match todo,xs with
    | nil,nil => (true,1)
    | close last::tail,_ => if pos =? last then let '(ok,n) := frame_loop k tail pos xs in (ok,S n) else (false,1)
    | want ty::tail, Cell (Some t) last::rest => if kind_eq (fst (layout t)) ty then
      let '(ok,n) := frame_loop k (fields t last ++ tail) (S pos) rest in (ok,S n) else (false,1)
    | _,_ => (false,1) end end.
Lemma frame_loop_correct fuel : forall todo pos xs, fst (frame_loop fuel todo pos xs) = scan fuel todo pos xs /\
  snd (frame_loop fuel todo pos xs) <= fuel.
Proof.
  induction fuel as [|k IH]; intros todo pos xs; [simpl;auto|].
  destruct todo as [|[ty|last] tail].
  - destruct xs; simpl; lia.
  - destruct xs as [|[[t|] stop] rest]; cbn [frame_loop scan fst snd]; try (split;[reflexivity|lia];fail).
    destruct (kind_eq (fst (layout t)) ty); [|simpl;lia].
    specialize (IH (fields t stop ++ tail) (S pos) rest); destruct (frame_loop _ _ _ _); simpl in *; intuition lia.
  - cbn [frame_loop scan]; destruct (pos =? last); [|simpl;lia]; specialize (IH tail pos xs);
      destruct (frame_loop _ _ _ _); simpl in *; intuition lia.
Qed.
Fixpoint read_items xs : option (list item) * nat := match xs with nil => (Some nil,1)
  | r::rest => let '(s,k) := read_items rest in (item_step (Framing.code r) s,S k) end.
Lemma read_visits xs : read_items xs = (fold_right item_step (Some nil) (map Framing.code xs),S (length xs)).
Proof. induction xs; cbn; rewrite ?IHxs; reflexivity. Qed.

(** Scope checks visit every input field once. Sibling evaluations may
    be eager. The second projection includes all visits in that case. *)
Definition checked (a b : bool*nat) := (fst a && fst b,S (snd a + snd b)).
Fixpoint tree_scope g h t := match t with
  | ClosedTarget.node o a b => checked (tree_scope g h a) (tree_scope g (under o h) b)
  | rank _ => (true,1) | _ => (scoped_name g h t,1) end.
Lemma tree_scope_spec t : forall g h, tree_scope g h t = (scoped_tree g h t,size t).
Proof. induction t; cbn; intros; rewrite ?IHt1, ?IHt2; reflexivity. Qed.
Fixpoint arrows_scope g h (xs : list (nat*tree)) := match xs with nil => (true,1)
  | (_,t)::ts => checked (tree_scope g h t) (arrows_scope g h ts) end.
Definition path_scope g h p := checked (tree_scope g h (fst p)) (arrows_scope g h (snd p)).
Lemma path_scope_spec g h p : path_scope g h p = (scoped_path g h p,S (path_cost p)).
Proof.
  unfold path_scope, scoped_path, path_cost; rewrite tree_scope_spec.
  assert (forall xs, arrows_scope g h xs = (forallb (fun q => scoped_tree g h (snd q)) xs,work_arrows xs)).
  { induction xs as [|[k t] xs IH]; cbn; [auto|rewrite IH,tree_scope_spec; reflexivity]. }
  rewrite H; reflexivity.
Qed.
Fixpoint code_scope g h c := match c with
  | occurrence nm => (scoped_name g h nm,1) | sort_code _ => (true,1)
  | product_code a b => checked (code_scope g h a) (code_scope g (S h) b)
  | lambda_code a B b => checked (checked (code_scope g h a) (tree_scope g (S h) B)) (code_scope g (S h) b)
  | application_code A B f a => checked (checked (checked (tree_scope g h A) (tree_scope g (S h) B)) (code_scope g h f)) (code_scope g h a)
  | cast_code t d l r => checked (checked (checked (code_scope g h t) (code_scope g h d)) (path_scope g h l)) (path_scope g h r)
  | use_code i a => checked (i <? g,1) (code_scope g h a) end.
Lemma code_scope_spec c : forall g h, fst (code_scope g h c) = scoped_code g h c /\ snd (code_scope g h c) <= 5*length_code c.
Proof.
  induction c; intros g h; cbn [code_scope scoped_code length_code checked fst snd]; rewrite ?tree_scope_spec, ?path_scope_spec.
  all: repeat match goal with
    | H : forall _ _, _ |- context[code_scope ?g ?h ?c] =>
      let K := fresh in pose proof (H g h) as K; lazymatch type of K with context[code_scope g h c] => clear H end end.
  all: cbn [fst snd]; intuition congruence || intuition lia.
Qed.
Fixpoint scope_file f : nat * (bool*nat) := match f with empty_lib => (0,(true,1))
  | next_entry p c T => let '(g,prior) := scope_file p in
    (S g,checked (checked prior (code_scope g 0 c)) (tree_scope g 0 T)) end.
Lemma scope_file_spec f : fst (scope_file f) = entries f /\ fst (snd (scope_file f)) = scoped_file f /\
  snd (snd (scope_file f)) <= 5*words f.
Proof.
  induction f; [simpl;lia|]; cbn [scope_file]; destruct (scope_file f) as [g [v k]]; cbn [fst snd] in IHf.
  destruct IHf as [-> [-> B]]; pose proof (code_scope_spec proof (entries f) 0).
  rewrite tree_scope_spec; cbn [fst snd checked entries scoped_file words]; intuition congruence || intuition lia.
Qed.

Definition frontend (xs : list record) : measured (option CompactMachine.library) :=
  let n := length xs in let '(ok,fsteps) := frame_loop (S (2*n)) (want Framing.library::nil) 0 xs in
  if ok then let '(items,k) := read_items xs in
    let filtered := match items with Some (library_item f::nil) => Some f | _ => None end in
    Meter filtered (n+fsteps+k+1) (5*fsteps+k+1) (S k)
  else Meter None (n+fsteps+1) (5*fsteps+1) 1.
Lemma front_spec xs :
  out (frontend xs) = (if framed Framing.library xs then parse xs else None) /\
  visits (frontend xs) <= 5*(S (length xs)) /\
  scratch (frontend xs) <= 12*(S (length xs)) /\ retained (frontend xs) <= 2+length xs.
Proof.
  unfold frontend,framed; pose proof (frame_loop_correct (S (2*length xs)) (want Framing.library::nil) 0 xs) as H.
  destruct (frame_loop _ _ _ _) as [ok k]; cbn [fst snd] in H; destruct H as [<- H].
  destruct ok; rewrite ?read_visits; unfold parse; cbn [out visits scratch retained]; intuition lia.
Qed.
Definition run_records xs : measured bool :=
  sequence (frontend xs) (fun parsed => match parsed with
    | None => pure false
    | Some f => let '(_, (ok,k)) := scope_file f in
        if ok then let r := verify f in Meter (accepted (out r)) (k+visits r) (Nat.max k (scratch r)) (retained r)
        else Meter false k k 0 end).
Definition cited xs := match parse xs with Some f => all_citations f | None => 0 end.
Definition longest xs := match parse xs with Some f => CompactMachine.longest f | None => 1 end.
Definition live_words {A} (r : measured A) := retained r + scratch r.

(** One block contains a bounded number of RAM words. Persistent input,
    stack frames, local/global slots and result descriptors are kept by
    pointer. The scope/path/comparison scratch areas are reused. *)
Theorem compact_verification xs :
  (out (run_records xs) = true <-> exists g (F : file g), represents xs (encode_file F) /\ checked_file F) /\
  visits (run_records xs) <= 20*S (length xs) + cited xs /\
  live_words (run_records xs) <= 24*S (length xs) /\ cited xs <= longest xs * length xs.
Proof.
  pose proof (front_spec xs) as [V [W [B S]]].
  assert (budget : cited xs <= longest xs * length xs).
  { unfold cited,longest; destruct (parse xs) as [f|] eqn:E; [|lia].
    pose proof (parse_storage _ _ E); destruct (file_bounds f) as [_ [_ C]]; nia. }
  rewrite <- raw_check_exact; unfold run_records, raw_check, live_words, sequence; rewrite V.
  destruct (framed Framing.library xs); [destruct (parse xs) as [f|] eqn:P|];
    cbn [pure out visits scratch retained]; try solve [intuition lia].
  pose proof (parse_storage _ _ P) as N; pose proof (scope_file_spec f) as SS.
  destruct (scope_file f) as [g [ok k]]; cbn [fst snd] in SS.
  unfold CompactScope.check; rewrite scope_pass_exact; cbn [snd]; destruct SS as [_ [<- K]].
  destruct (file_bounds f) as [T [M _]]; pose proof (file_retained f); specialize (budget).
  unfold cited in *; rewrite P in *; destruct ok; cbn [out visits scratch retained andb]; intuition lia.
Qed.

Corollary statement_length_bound xs {g} (F : file g) : represents xs (encode_file F) ->
  (out (run_records xs) = true <-> checked_file F) /\
  visits (run_records xs) <= 20*S (length xs) + FileCosts.file_charges F /\
  live_words (run_records xs) <= 24*S (length xs) /\
  FileCosts.file_charges F <= FileCosts.longest (signature F) * length xs.
Proof.
  intros [M W]; apply framing_exact in M.
  assert (P : parse xs = Some (encode_file F)) by (unfold parse; rewrite W,(read_library _ (encoded_scope F)); reflexivity).
  destruct (compact_verification xs) as [V B]; rewrite <- raw_check_exact in V; unfold raw_check in V; rewrite M,P in V.
  unfold CompactScope.check in V; rewrite scope_pass_exact in V; cbn [snd] in V; rewrite encoded_scope in V.
  cbn [andb] in V; rewrite verify_encoded in V; split; auto.
  unfold cited,longest in B; rewrite P,file_charge_identity,longest_encoded in B; exact B.
Qed.
