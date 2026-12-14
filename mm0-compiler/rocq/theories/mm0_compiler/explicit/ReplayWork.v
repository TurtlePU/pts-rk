From Stdlib Require Import List PeanoNat Bool Lia Arith.Wf_nat.
From PTSrk.MM0Compiler.Explicit Require Mixed PhysicalRelease.
Import ListNotations.

(** A prefix unifier has one instruction at each constructor, saved
    reference, formal and dummy. A hypothesis delimiter starts a new root.
    A UTermSave has the same arity as UTerm. URef never opens a saved tree. *)
Inductive token := head (arity:nat) | leaf | delimiter.
Definition fan t := match t with head n=>n | _=>0 end.
Fixpoint edges ts := match ts with []=>0 | t::xs=>fan t+edges xs end.
Inductive parses : nat->list token->Prop :=
| done : parses 0 []
| new_root ts : parses 1 ts -> parses 0 (delimiter::ts)
| node n pending ts : parses (pending+n) ts -> parses (S pending) (head n::ts)
| use pending ts : parses pending ts -> parses (S pending) (leaf::ts).
Lemma children_paid pending ts : parses pending ts -> pending+edges ts<=length ts.
Proof. induction 1; cbn [edges fan length]; lia. Qed.

(** The matcher removes a schema-node key from its unvisited directory the
    first time it inspects that node. Each later visit checks the previously
    recorded target ID. Children are enqueued only on the first visit. *)
Definition graph := list (nat*list nat).
Fixpoint slots (g:graph) := match g with []=>0 | (_,xs)::tl=>length xs+slots tl end.
Definition vertices (g:graph) := map (fun node=>head (length (snd node))) g.
Lemma slot_count g : edges (vertices g)=slots g.
Proof. induction g as [|[i ns] g IH]; [reflexivity|]. change (length ns+edges (vertices g)=length ns+slots g); now rewrite IH. Qed.
Lemma slot_app g h : slots (g++h)=slots g+slots h.
Proof. induction g as [|[i ns] g IH]; cbn; lia. Qed.
(** Every node comes from its own constructor position in the unifier.
    The rest consists of unused constructors, references and delimiters. *)
Inductive positions : list token->list token->Prop :=
| no_positions ts : positions [] ts
| keep t xs ys : positions xs ys -> positions (t::xs) (t::ys)
| skip t xs ys : positions xs ys -> positions xs (t::ys).
Lemma positions_weight xs ys : positions xs ys -> edges xs<=edges ys.
Proof. induction 1; cbn; lia. Qed.
Definition origin g ts := positions (vertices g) ts.
Inductive walk : graph->list nat->nat->Prop :=
| stop g : walk g [] 0
| known g x pending k : ~In x (map fst g) -> walk g pending k -> walk g (x::pending) (S k)
| inspect pre x ns post pending k : walk (pre++post) (ns++pending) k ->
    walk (pre++(x,ns)::post) (x::pending) (S k).
Lemma visits g pending k : walk g pending k -> k<=length pending+slots g.
Proof. induction 1; try rewrite !slot_app in *; rewrite ?length_app in *; cbn [slots length] in *; lia. Qed.

Lemma walk_total g xs : exists k,walk g xs k.
Proof.
  remember (length xs+slots g+length g) as fuel eqn:F. revert g xs F.
  induction fuel as [fuel IH] using lt_wf_ind; intros g [|x xs] F; [exists 0; constructor|].
  destruct (in_dec Nat.eq_dec x (map fst g)) as [hit|old].
  - apply in_map_iff in hit as [[j ns] [E J]]. cbn in E; subst j.
    apply in_split in J as [pre [post ->]].
    destruct (IH (length (ns++xs)+slots (pre++post)+length (pre++post))) with (g:=pre++post) (xs:=ns++xs)
      as [k K]; [rewrite !length_app,!slot_app in *;cbn in *;lia|reflexivity|exists (S k);now constructor].
  - destruct (IH (length xs+slots g+length g)) with (g:=g) (xs:=xs) as [k K]; [cbn in F;lia|reflexivity|].
    exists (S k); now apply known.
Qed.
Record schema := Schema { descriptors:nat; code:list token; dag:graph;
  parsed:parses 1 code; locations:origin dag code }.
Definition width u:=1+descriptors u+length (code u).
Theorem match_cost u roots work : walk (dag u) roots work -> work<=length roots+length (code u).
Proof. intro W. pose proof (visits _ _ _ W). pose proof (positions_weight _ _ (locations u)) as P.
  rewrite slot_count in P. pose proof (children_paid _ _ (parsed u)); lia. Qed.
Definition max_width (us:list schema) := fold_right (fun u m=>Nat.max (width u) m) 1 us.
Lemma maximum us i u : nth_error us i=Some u -> width u<=max_width us.
Proof. revert i; induction us;intros [|i] H; cbn [nth_error max_width fold_right] in *;try discriminate;
  [injection H as <-; apply Nat.le_max_l|eapply Nat.le_trans;[eapply IHus;exact H|apply Nat.le_max_r]]. Qed.
Lemma positive us : 1<=max_width us.
Proof. induction us; [reflexivity|]. change (1<=Nat.max (width a) (max_width us)); lia. Qed.
Definition replay_width laws definitions := Nat.max (max_width laws) (max_width definitions).

(** Separate the two variadic stack operations from table reads. In a valid
    proof the total arity of Term and Cong is paid by pushes and pops, even
    for a primitive operator wider than every theorem or definition. *)
Fixpoint expressions s := match s with []=>0 | Mixed.expr _::tl=>S (expressions tl)
                                      | _::tl=>expressions tl end.
Fixpoint obligations s := match s with []=>0 | Mixed.owed _ _::tl=>S (obligations tl)
                                      | _::tl=>obligations tl end.
Definition stack (s:Mixed.state) := fst (fst s).
Definition built x c y := match c with Mixed.term _ _=>S (expressions (stack x))-expressions (stack y) | _=>0 end.
Definition split_ x c y := match c with Mixed.cong=>S (obligations (stack y))-obligations (stack x) | _=>0 end.
Lemma counts xs s :
  expressions (map Mixed.expr xs++s)=length xs+expressions s /\ obligations (map Mixed.expr xs++s)=obligations s.
Proof. induction xs; cbn; intuition. Qed.
Lemma ports xs s :
  expressions (map Mixed.port xs++s)=expressions s /\ obligations (map Mixed.port xs++s)=length xs+obligations s.
Proof. induction xs as [|[a b] xs IH]; cbn; intuition. Qed.
Lemma proofs xs s :
  expressions (map Mixed.value xs++s)=expressions s /\ obligations (map Mixed.value xs++s)=obligations s.
Proof. induction xs as [|[a b] xs IH]; cbn; intuition. Qed.
Lemma stack_charge O hs L x c ev y : Mixed.step O hs L x c ev y ->
  built x c y+expressions (stack y)<=1+expressions (stack x) /\
  split_ x c y+obligations (stack x)<=1+obligations (stack y).
Proof. destruct 1; unfold built,split_,stack; cbn [fst expressions obligations];
  repeat first [rewrite (proj1 (counts _ _))|rewrite (proj2 (counts _ _))|
    rewrite (proj1 (ports _ _))|rewrite (proj2 (ports _ _))|
    rewrite (proj1 (proofs _ _))|rewrite (proj2 (proofs _ _))]; split;try lia; unfold p; cbn; lia. Qed.

(** Table work is measured at the referenced row. A theorem case allows a
    full scan of all its formals, DAG node headers and child slots. An unfold
    case charges every first and repeated visit of the actual matcher. *)
Section Cost.
Variables laws defs:list schema.
Inductive scan : Mixed.command->nat->Prop :=
| constant c : (match c with Mixed.invoke _ _ | Mixed.unfold_=>False | _=>True end) -> scan c 1
| theorem keep i u : nth_error laws i=Some u ->
    scan (Mixed.invoke keep i) (1+descriptors u+length (code u)+slots (dag u))
| unfold_ i u root reads : nth_error defs i=Some u -> walk (dag u) [root] reads ->
    scan Mixed.unfold_ (1+descriptors u+2*reads).
Lemma per_scan c work : scan c work -> work<=3*replay_width laws defs.
Proof. intro H; destruct H; unfold replay_width; pose proof (positive laws).
  - lia.
  - pose proof (maximum _ _ _ H); pose proof (positions_weight _ _ (locations u)) as P.
    rewrite slot_count in P; pose proof (children_paid _ _ (parsed u));unfold width in *;lia.
  - pose proof (maximum _ _ _ H); pose proof (match_cost _ _ _ H0); cbn [length] in *;unfold width in *;lia.
Qed.
Variables (O:Mixed.operations) (hs:list nat) (L:nat->nat->Prop).
Inductive replay : Mixed.state->list (Mixed.command*Mixed.event)->Mixed.state->nat->Prop :=
| end_ x : replay x [] x 0
| do_ x c e y tl z visits rest : Mixed.step O hs L x c e y -> scan c visits ->
    replay y tl z rest -> replay x ((c,e)::tl) z (1+built x c y+split_ x c y+visits+rest).
(** A checked scope supplies the earlier rows read by the two instructions.
    Other opcodes never read a theorem or definition unifier. *)
Definition reads_present c := match c with
  | Mixed.invoke _ i=>exists u,nth_error laws i=Some u
  | Mixed.unfold_=>exists i u,nth_error defs i=Some u
  | _=>True end.
Lemma scan_total c : reads_present c -> exists work,scan c work.
Proof. destruct c; cbn; intros H; try solve [exists 1;constructor;exact I].
  - destruct H as [u I]; eexists; now apply theorem with (u:=u).
  - destruct H as [i [u I]],(walk_total (dag u) [0]) as [k W].
    eexists; eapply unfold_;eauto.
Qed.
Lemma measured_trace x cs y : Mixed.run O hs L x cs y -> Forall (fun op=>reads_present (fst op)) cs ->
  exists v,replay x cs y v.
Proof. induction 1; intro F; [eexists;constructor|]. inversion F; subst.
  destruct (scan_total c) as [k K]; [assumption|]. destruct IHrun as [t R];[assumption|].
  eexists;econstructor;eassumption. Qed.
Lemma trace_bound x cs y w : replay x cs y w ->
  w+expressions (stack y)+obligations (stack x)<=length cs*(3+3*replay_width laws defs)+expressions (stack x)+obligations (stack y).
Proof. induction 1; [lia|]. cbn [length Nat.mul]; destruct (stack_charge _ _ _ _ _ _ _ H);
  pose proof (per_scan _ _ H0);lia. Qed.
Theorem replay_bound init cs heap a p k w : replay ([],map Mixed.expr init,0) cs ([Mixed.proof a p],heap,k) w ->
  w<=length cs*(3+3*replay_width laws defs).
Proof. intro H; pose proof (trace_bound _ _ _ _ H);cbn in H0;lia. Qed.
End Cost.
Print Assumptions match_cost.
Print Assumptions replay_bound.
