From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import BlockNames ClosedTarget Intervals PairSchedule BorrowedCursor MarkedCursor CompactMachine
  PRAMClassifier PRAMMarks PRAMMarkProgram PRAMScan PRAMNames PRAMProgram PRAMJobs PRAMViews.
Import ListNotations.

(** The prepared file permits rigid global symbols. This semantics of a
    marked contraction works directly on those trees, in any subterm. *)
Fixpoint contract (s:tree) p : option tree :=
  match s with
  | node o l r=>match p with
    | 0=>match o,l with app_tag,node lam_tag _ b=>Some (substitute 0 r b) | _,_=>None end
    | S q=>if q<?size l then option_map (fun v=>node o v r) (contract l q)
           else option_map (node o l) (contract r (q-size l)) end
  | _=>None end.

Lemma contract_splice s : forall p t, contract s p=Some t ->
  exists a b v, splice s p t a b v.
Proof.
  induction s as [i|i|i|o l I r J]; intros p t E; try discriminate.
  destruct p as [|p].
  - destruct o; try discriminate; destruct l as [i|i|i|o a b]; try discriminate.
    destruct o; try discriminate; injection E as <-; exists a,b,r; constructor; [reflexivity|].
    exists [],[]; cbn [length List.app]; now rewrite !app_nil_r.
  - change ((if p<?size l then option_map (fun v=>node o v r) (contract l p)
       else option_map (node o l) (contract r (p-size l)))=Some t) in E.
    destruct (Nat.ltb_spec p (size l)) as [L|R].
    + destruct (contract l p) as [u|] eqn:C; try discriminate; injection E as <-.
      destruct (I _ _ C) as (a&b&v&S); eauto using splice_left.
    + destruct (contract r (p-size l)) as [u|] eqn:C; try discriminate; injection E as <-.
      destruct (J _ _ C) as (a&b&v&S); replace (Datatypes.S p) with (Datatypes.S (size l+(p-size l))) by lia;
        eauto using splice_right.
Qed.

Lemma selected_contract s : forall p a b v,
  subtree s p=Some (redex a b v) -> exists t, contract s p=Some t.
Proof.
  induction s as [i|i|i|o l I r J]; intros [|p] a b v E; cbn [subtree] in E; try discriminate.
  - unfold redex in E; inversion E; subst; eexists;reflexivity.
  - change (exists t,(if p<?size l then option_map (fun v=>node o v r) (contract l p)
       else option_map (node o l) (contract r (p-size l)))=Some t).
    destruct (p<?size l); [destruct (I _ _ _ _ E)|destruct (J _ _ _ _ E)]; rewrite H; eexists;reflexivity.
Qed.

Theorem check_contract s p t : PRAMMarks.check_mark s p t=true <-> contract s p=Some t.
Proof.
  split.
  - intros E; unfold PRAMMarks.check_mark in E.
    destruct (subtree s p) as [[i|i|i|o f v]|] eqn:Q; try discriminate.
    destruct o; try discriminate; destruct f as [i|i|i|o a b]; try discriminate; destruct o; try discriminate.
    destruct (selected_contract s p a b v Q) as [u C].
    destruct (contract_splice s p u C) as (A&B&V&[K (pre&post&L&X&Y)]).
    rewrite Q in K; injection K as <- <- <-.
    assert (K : p+size (redex a b v)<=length (Intervals.prefix s)) by
      (rewrite X,!length_app,prefix_length;lia).
    apply (splice_test_spec _ _ _ _ _ _ K) in E; rewrite X,<- L,<- (prefix_length (redex a b v)),
      front_read,tail_read in E. assert (t=u) by (apply prefix_inj; congruence); congruence.
  - intro C; destruct (contract_splice s p t C) as (A&B&V&X); now apply (splice_agrees _ _ _ _ _ _ X).
Qed.

Lemma cursor_contract s : forall p t, fst (MarkedCursor.check_mark (build s) p t)=true <-> contract s p=Some t.
Proof.
  induction s as [i|i|i|o l I r J]; intros p t; try solve [split; discriminate].
  destruct p as [|p].
  - cbn [build MarkedCursor.check_mark]; rewrite ?(proj1 (build_info l)),?(proj1 (build_info r)).
    destruct o; try solve [split; discriminate].
    destruct l as [i|i|i|o a b]; try solve [split; discriminate]; destruct o; try solve [split;discriminate].
    rewrite (proj1 (test_job_spec _ _)); cbn [contract interpretation]; intuition congruence.
  - change (fst (match t with node o' x y => if op_eq o o' then descend_mark (build l) (build r) p x y
         (MarkedCursor.check_mark (build l)) (MarkedCursor.check_mark (build r)) else reject|_=>reject end)=true <->
       (if p<?size l then option_map (fun v=>node o v r) (contract l p) else option_map (node o l) (contract r (p-size l)))=Some t).
    destruct t as [k|k|k|o' x y]; try destruct (op_eq o o') as [<-|N]; unfold descend_mark;
      rewrite ?(proj2 (build_info l)); destruct (p<?size l);
      cbn [join_test fst reject]; rewrite ?andb_true_iff,?(proj1 (test_job_spec _ _)),?I,?J;
      cbn [interpretation]; rewrite ?(proj1 (build_info l)),?(proj1 (build_info r));
      match goal with |- context[option_map _ ?f]=>destruct f end; simpl; intuition congruence.
Qed.

Theorem parallel_cursor s p t : PRAMMarks.check_mark s p t=fst (MarkedCursor.check_mark (build s) p t).
Proof. apply Bool.eq_true_iff_eq; rewrite check_contract; symmetry; apply cursor_contract. Qed.

Record arrow := Arrow {source:tree; target:tree; source_at:nat; target_at:nat; mark:nat}.
Fixpoint edges (s:tree) at_ (xs:list (nat*tree)) :=
  match xs with []=>[] | (p,t)::rest=>Arrow s t at_ (at_+size s) p :: edges t (at_+size s) rest end.
Fixpoint tail_words (xs:list (nat*tree)) :=
  match xs with []=>[] | (_,t)::rest=>Intervals.prefix t++tail_words rest end.
Definition path_words (x:prepared_path) := Intervals.prefix (fst x)++tail_words (snd x).
Fixpoint endpoint s (xs:list (nat*tree)) :=
  match xs with []=>s | (_,t)::rest=>endpoint t rest end.
Definition accepts_arrow a := PRAMMarks.check_mark (source a) (mark a) (target a).
Lemma followed xs : forall s at_, fst (follow s xs)=
  if forallb accepts_arrow (edges s at_ xs) then Some (endpoint s xs) else None.
Proof.
  induction xs as [|[p t] xs IH]; intros s at_;[reflexivity|].
  cbn [edges forallb follow];change (accepts_arrow (Arrow s t at_ (at_+size s) p)) with (PRAMMarks.check_mark s p t);rewrite parallel_cursor.
  destruct (MarkedCursor.check_mark (build s) p t) as [[|] k];[|reflexivity].
  cbn [fst andb endpoint];specialize (IH t (at_+size s)); destruct (follow t xs);exact IH.
Qed.
Definition literal_edge s t:=if tree_eq s t then true else false.
Lemma endpoints_test s t : fst (test_job (BorrowedCursor.unshifted s) t)=literal_edge s t.
Proof.
  apply Bool.eq_true_iff_eq; rewrite (proj1 (test_job_spec _ _));cbn [interpretation];
    unfold literal_edge;destruct (tree_eq s t);intuition discriminate.
Qed.
Definition path_bits l r x y :=
  forallb accepts_arrow (edges (fst l) x (snd l)++edges (fst r) y (snd r)) &&
  literal_edge (endpoint (fst l) (snd l)) (endpoint (fst r) (snd r)).
Theorem paths_bit l r x y : out (path_compare l r)=path_bits l r x y.
Proof.
  unfold path_bits,path_compare,check_paths; rewrite forallb_app.
  pose proof (followed (snd l) (fst l) x) as L; pose proof (followed (snd r) (fst r) y) as R.
  destruct (follow (fst l) (snd l)) as [u k],(follow (fst r) (snd r)) as [v j].
  cbn [fst] in L,R; destruct (forallb _ (edges (fst l) _ _)),(forallb _ (edges (fst r) _ _));subst u v;try reflexivity.
  pose proof (endpoints_test (endpoint (fst l) (snd l)) (endpoint (fst r) (snd r))) as E;
    destruct (test_job _ _) as [ok n];exact E.
Qed.

Definition placed text at_ t := at_+size t<=length text /\ slice text at_ (size t)=Intervals.prefix t.
Lemma placed_here pre t post : placed (pre++Intervals.prefix t++post) (length pre) t.
Proof. unfold placed; rewrite !length_app,prefix_length; split;[lia|];rewrite <- prefix_length;apply offset_slice. Qed.
Lemma edge_pointers xs s pre post : forall a, In a (edges s (length pre) xs) ->
  let text:=pre++Intervals.prefix s++tail_words xs++post in
  placed text (source_at a) (source a) /\ placed text (target_at a) (target a).
Proof.
  revert s pre; induction xs as [|[p t] xs IH]; intros s pre a I;[contradiction|].
  cbn [edges] in I; cbn [tail_words]. destruct I as [<-|I].
  - cbn [source_at source target_at target]; split.
    + apply placed_here.
    + rewrite <- (prefix_length s),<- length_app; rewrite !app_assoc.
      pose proof (placed_here (pre++Intervals.prefix s) t (tail_words xs++post)) as H;now rewrite !app_assoc in H.
  - specialize (IH t (pre++Intervals.prefix s) a); rewrite length_app,prefix_length in IH.
    specialize (IH I); now rewrite !app_assoc in *.
Qed.
Definition arc_trace w text a := arrow_stages w text (source_at a) (target_at a)
  (size (source a)) (size (target a)) (PRAMClosed.annotated 0 (source a))
  (PRAMMarkIndex.kinds (source a)) (PRAMMarkIndex.lengths (source a)) (mark a).
Definition weight_edges xs := fold_right (fun a n=>size (target a)+1+n) 0 xs.
Lemma edges_weight s at_ xs : weight_edges (edges s at_ xs)+1=work_arrows xs.
Proof. revert s at_;induction xs as [|[p t] xs IH]; intros;[reflexivity|].
  specialize (IH t (at_+size s));change (size t+1+weight_edges (edges t (at_+size s) xs)+1=1+size t+work_arrows xs); lia. Qed.
Lemma edge_mass xs a : In a xs -> size (target a)+1<=weight_edges xs.
Proof. induction xs as [|b xs IH];[contradiction|];change (In a (b::xs)->size (target a)+1<=size (target b)+1+weight_edges xs);intros [<-|I];[lia|specialize (IH I);lia]. Qed.

Theorem path_fleet w l pre post :
  let text:=pre++path_words l++post in let es:=edges (fst l) (length pre) (snd l) in
  let runs:=map (arc_trace w text) es in let n:=path_cost l in
  PRAMNames.fits w text -> Forall (Forall legal_stage) runs /\
  fleet_work runs<=1000*n*(scan_depth n+1) /\ fleet_span runs<=1000*(scan_depth n+1) /\
  forall a, In a es -> exists z, In z (arc_trace w text a) /\ output z 0=Nat.b2n (accepts_arrow a).
Proof.
  intros text es runs n F.
  assert (W:weight_edges es<=n) by (pose proof (edges_weight (fst l) (length pre) (snd l)); unfold n,path_cost,es;lia).
  assert (K:forall a, In a es -> let tr:=arc_trace w text a in
    Forall legal_stage tr /\ work tr<=(size (target a)+1)*(1000*(scan_depth n+1)) /\
    span tr<=1000*(scan_depth n+1) /\ exists z, In z tr /\ output z 0=Nat.b2n (accepts_arrow a)).
  { intros a I tr; destruct (edge_pointers _ _ _ post _ I) as [[SB S][TB T]].
    assert (E:text=pre++Intervals.prefix (fst l)++tail_words (snd l)++post) by
      (unfold text,path_words; now rewrite <-app_assoc).
    rewrite <-E in SB,TB,S,T.
    destruct (arrow_pram w _ _ _ 0 _ _ (mark a) F SB TB S T) as (L&A&B&C).
    pose proof (edge_mass _ _ I);pose proof (PRAMTables.scan_depth_mono (size (target a)) n ltac:(lia));
       change (work tr<=1000*(size (target a)+1)*(scan_depth (size (target a))+1)) in A;
       change (span tr<=1000*(scan_depth (size (target a))+1)) in B;split;[exact L|];split;[nia|];split;[lia|exact C]. }
  pose proof (fleet_bounds (arc_trace w text) es (fun a=>size (target a)+1)
    (1000*(scan_depth n+1)) (1000*(scan_depth n+1)) ltac:(intros a I;destruct (K _ I) as [L [W0 [B0 C0]]];repeat split || assumption)) as [L [A B]].
  change (fleet_work runs<=weight_edges es*(1000*(scan_depth n+1))) in A.
  split;[exact L|];split;[nia|];split;[exact B|];intros a I; exact (proj2 (proj2 (proj2 (K _ I)))).
Qed.

Lemma last_append_one {A} (xs:list A) x default : last (xs++[x]) default=x.
Proof. induction xs;[reflexivity|];destruct xs;simpl in *;auto. Qed.
Lemma last_cons_nonempty {A} (x:A) xs a default : last (x::xs++[a]) default=a.
Proof. change (last ((x::xs)++[a]) default=a);apply last_append_one. Qed.
Lemma arc_port w text a :
  PRAMNames.fits w text -> placed text (source_at a) (source a) ->placed text (target_at a) (target a) ->
  let s:=last (arc_trace w text a) (PRAMInlineProgram.scalar 0) in
  0<lanes s /\ output s 0=Nat.b2n (accepts_arrow a).
Proof.
  intros F [SB S] [TB T] s; unfold s,arc_trace,accepts_arrow.
  rewrite <- (PRAMArrows.indexed_arrow w text (source_at a) (target_at a) 0 (source a) (target a) (mark a) F SB TB S T).
  unfold arrow_stages,PRAMArrows.mark_check;destruct (PRAMMarkIndex.indexed_mark _ _ _) as [d|];[|split;[exact Nat.lt_0_1|reflexivity]].
  destruct (_<=?_);[|split;[exact Nat.lt_0_1|reflexivity]].
  cbn [List.app];match goal with |- context[PRAMInlineProgram.full_inline ?ar ?bs ?t]=>generalize (PRAMInlineProgram.full_inline ar bs t) as xs end;intro xs.
  destruct xs as [|x xs];[split;[exact Nat.lt_0_1|reflexivity]|].
  match goal with |- context[last (?d::?e::(x::xs)++[?f;?g]) ?a] =>
    assert (K:last (d::e::(x::xs)++[f;g]) a=g) by
        (change (last ((d::e::x::xs)++[f;g]) a=g);replace [f;g] with ([f]++[g]) by reflexivity;rewrite app_assoc;apply last_append_one);rewrite K end;
  split;[exact Nat.lt_0_1|reflexivity].
Qed.
