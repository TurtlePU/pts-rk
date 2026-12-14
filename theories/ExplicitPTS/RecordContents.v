From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMParallelFrame
  RAMScopeFields RAMScopeLanes RAMDeclarations RAMFrameLanes Paths TheoremFile ClosedTarget CompactViews CompactMachine CompactScope
  CompactRecords CompactRefinement MarkedCursor ParallelJudgments RecordRequests RecordDecision FileBindings FileClass.

Import ListNotations.
Definition kind_of i:=match i with CompactRecords.ordinary _=>Framing.raw|term_item _=>term|trail_item _=>trail
  |arrows_item _=>Framing.arrows|library_item _=>Framing.library end.
Definition allowed k:=match k with ctx|claim=>False|_=>True end.
Lemma accepts_fields t fields rest : allowed (fst (layout t)) -> map kind_of fields=snd (layout t) ->
  exists i, kind_of i=fst (layout t) /\ push_item t (fields++rest)=Some (i::rest).
Proof.
  destruct t;cbn [layout fst snd allowed];intros K H;try contradiction.
  all: repeat match type of H with
    | map _ ?xs = _::_=>destruct xs as [|it tail];cbn [map] in H;[discriminate|injection H as A H;destruct it;cbn [kind_of] in A;try discriminate;clear A]
    | map _ ?xs = []=>destruct xs;cbn [map] in H;[clear H|discriminate]
    end;cbn [app push_item];eexists;split;[shelve|reflexivity].
Unshelve. all: reflexivity.
Qed.
Lemma children_allowed t : allowed (fst (layout t)) -> Forall allowed (snd (layout t)).
Proof. destruct t;cbn [allowed layout fst snd];intros;try contradiction;repeat constructor. Qed.
Definition stack xs:=fold_right item_step (Some []) (map Framing.code xs).
Lemma parse_stack :
  (forall k p xs stop tl,parses k p xs stop tl -> allowed k ->forall s,stack tl=Some s ->
       exists i,kind_of i=k /\ stack xs=Some (i::s)) /\
  (forall ks p xs stop tl,parse_children ks p xs stop tl -> Forall allowed ks -> forall s,stack tl=Some s ->
       exists fields,map kind_of fields=ks /\ stack xs=Some (fields++s)).
Proof.
  apply parse_ind.
  - intros k p t stop xs ys E C IH A s Out;subst k.
    destruct (IH (children_allowed t A) _ Out) as [fields [Kinds Stack]].
    destruct (accepts_fields t fields s A Kinds) as [i [K W]];exists i;split;auto;
      change (item_step (Some t) (stack xs)=Some (i::s));now rewrite Stack.
  - intros p xs A s S;exists [];auto.
  - intros k ks p xs mid ys stop zs X IH Y J A s T;inversion A as [|? ? Ak As];subst.
    destruct (J As s T) as [rest [K W]],(IH Ak _ W) as [i [V D]];exists (i::rest);cbn [map app];now rewrite V,K.
Qed.
Theorem framed_file_total xs : framed Framing.library xs=true ->exists f,parse xs=Some f /\ CompactRecords.represents xs f.
Proof.
  intro F;apply framing_exact in F as [stop P].
  destruct (proj1 parse_stack _ _ _ _ _ P I [] eq_refl) as [it [K V]];destruct it;try discriminate.
  assert (W : parse xs=Some f) by (unfold parse;change (match stack xs with Some [library_item v]=>Some v|_=>None end=Some f);now rewrite V).
  exists f;split;auto;split;[now exists stop|now apply parse_spells].
Qed.

(** This decoder specifies the contents addressed by record pointers. The
    parallel program implements reads through the indexed token arrays. *)
Lemma emit_suffix x : forall p xs ys,emit p x (xs++ys)=emit p x xs++ys.
Proof. induction x;intros;cbn [emit app];rewrite <- ?IHx,<- ?IHx1,<- ?IHx2,<- ?IHx3,<- ?IHx4;reflexivity. Qed.
Definition read_item xs p:=match stack (firstn (ends xs p-p) (skipn p xs)) with
  |Some [it]=>Some it|_=>None end.
Lemma item_at xs p it : placed xs p (item_node it) -> prepends it ->read_item xs p=Some it.
Proof.
  intros X A;pose proof (located_end _ _ _ X) as Z;destruct X as [tl X].
  unfold read_item;rewrite Z;replace (p+nodes (item_node it)-p) with (nodes (item_node it)) by lia.
  rewrite X;change (emit p (item_node it) tl) with (emit p (item_node it) ([]++tl)).
  rewrite emit_suffix,firstn_app,emitted_size;cbn [length];rewrite Nat.add_0_r,Nat.sub_diag;cbn [firstn];rewrite app_nil_r.
  rewrite firstn_all2 by (rewrite emitted_size;cbn;lia);unfold stack;rewrite emitted_tags;cbn [map];rewrite (A []);reflexivity.
Qed.
Definition contents_at xs:=Arrays
  (fun p=>match read_item xs p with Some (CompactRecords.ordinary t)=>t|_=>rank 0 end)
  (fun p=>match read_item xs p with Some (term_item c)=>erase c|_=>rank 0 end)
  (fun p=>match read_item xs p with Some (trail_item q)=>q|_=>(rank 0,[]) end).
Theorem contents_laws xs : reads_raw xs (contents_at xs) /\ reads_proofs xs (contents_at xs) /\ reads_paths xs (contents_at xs).
Proof.
  split;[intros p t X;unfold contents_at;cbn [ordinary];now rewrite (item_at _ _ (CompactRecords.ordinary t) X (read_raw t))|].
  split;[intros p c X [g [h V]];unfold contents_at;cbn [erased];now rewrite (item_at _ _ (term_item c) X (read_code _ _ _ V))
    |intros p l X;unfold contents_at;cbn [paths];now rewrite (item_at _ _ (trail_item l) X (read_trail l))].
Qed.
Definition all_records xs :=
  RAMFrameLanes.frame_bit xs Framing.library && flag xs &&
  record_bit xs (file_indices xs (RAMScopeLanes.count xs)) (contents_at xs).
Theorem full_decision xs : all_records xs=true <->
  exists g (F:file g),CompactRecords.represents xs (encode_file F) /\ checked_file F.
Proof.
  rewrite <-raw_check_exact;unfold all_records,raw_check;rewrite frame_exact.
  destruct (framed Framing.library xs) eqn:F;[|reflexivity].
  destruct (framed_file_total _ F) as [f [W V]];rewrite W,(scoped_flag _ _ V (parsed_lexical _ _ W)),(file_count _ _ V).
  unfold CompactScope.check;rewrite scope_pass_exact;cbn [snd].
  destruct (scoped_file f) eqn:Sc;[|reflexivity].
  destruct (contents_laws xs) as [R [E P]];rewrite (file_agreement _ _ _ V Sc R E P);reflexivity.
Qed.
