From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMAncestors RAMDeclarations
  PRAMScan PRAMProgram Paths ClosedTarget CompactMachine CompactScope CompactRecords CompactViews ParallelJudgments RecordRequests RecordDecision FileBindings.
Import ListNotations.

(** The only root erased by the term encoding is the subject edge of a
    cast. Pointer doubling skips an arbitrarily high chain of casts. *)
Inductive head:=universe (r:nat)|zero_index|other.
Definition head_of t:=match t with rank r=>universe r|index 0=>zero_index|_=>other end.
Definition rank_of h:=match h with universe r=>Some r|_=>None end.
Definition raw_head xs i:=match tag_at xs i with Some (rSort r)=>universe r|Some (rVar 0)=>zero_index|_=>other end.
Definition direct_head xs i:=match tag_at xs i with Some (eSort r)=>universe r|Some (eVar 0)=>zero_index|_=>other end.
Definition skip_cast xs i:=if tags xs i=?opcode eCast then S i else i.
Definition skip_stage xs:=Stage (length xs) (banks (tags xs) empty)
  (Publish Lane (Select (eqE (ReadAt LeftBank Lane) (Const (opcode eCast))) (plusE Lane (Const 1)) Lane)) (skip_cast xs).
Lemma skip_legal xs : legal_stage (skip_stage xs).
Proof. split;intros;[split;[assumption|]|assumption];unfold write_at,skip_stage,skip_cast;
  cbn [inputs PRAMProgram.local PRAMProgram.execute eval eqE plusE calculate banks output fst snd];destruct (tags xs i =? opcode eCast);cbn;lia. Qed.
Definition first_token xs p:=jump (skip_cast xs) (scan_depth (length xs)) p.
Definition erased_head xs p:=direct_head xs (first_token xs p).
Lemma raw_head_at xs p t : placed xs p (raw_node t) ->raw_head xs p=head_of t.
Proof. intro X;unfold raw_head;rewrite (known_tag _ _ _ X);destruct t;try destruct o;try destruct k;reflexivity. Qed.
Lemma skip_at xs p x : placed xs p x ->skip_cast xs p=if opcode (top x)=?opcode eCast then S p else p.
Proof. intro X;unfold skip_cast,tags;now rewrite (located_head _ _ _ X). Qed.
Lemma head_route xs c : forall p, placed xs p (proof_node c) -> name_only c ->
  (exists g h,scoped_code g h c=true) ->
  exists q k, k<nodes (proof_node c) /\ route (skip_cast xs) (fun _=>0) p q k 0 /\ direct_head xs q=head_of (erase c).
Proof.
  induction c;intros p X Lex Scope.
  all: try solve [exists p,0;split;[apply nonempty_size|];split;[apply stationary;[rewrite (skip_at _ _ _ X);try destruct name;reflexivity|reflexivity]|];
    unfold direct_head;rewrite (known_tag _ _ _ X);destruct name || idtac;try destruct k;try reflexivity;
    specialize (Lex _ eq_refl);destruct Lex as [[? E]|[? E]];discriminate].
  destruct Scope as [g [h V]];cbn [scoped_code] in V;repeat rewrite andb_true_iff in V.
  pose proof (located_child _ _ _ 0 (proof_node c1) X eq_refl) as U.
  assert (W1:scoped_code g h c1=true) by tauto.
  destruct (IHc1 _ U (valid_name g h c1 W1) (ex_intro (fun g=>exists h,scoped_code g h c1=true) g (ex_intro _ h W1))) as [q [k [W [R Head]]]].
  exists q,(S k);split;[cbn [proof_node nodes];lia|];split;auto.
  assert (M:skip_cast xs p=child xs p 0) by (rewrite (skip_at _ _ _ X);reflexivity).
  rewrite <-M in R;exact (upstream (skip_cast xs) (fun _=>0) p q k 0 R).
Qed.
Theorem first_head xs c p g h : placed xs p (proof_node c) ->scoped_code g h c=true ->erased_head xs p=head_of (erase c).
Proof.
  intros X V;destruct (head_route _ _ _ X (valid_name g h _ V) (ex_intro _ g (ex_intro _ h V))) as [q [k [K [R H]]]].
  pose proof (located_size _ _ _ X);unfold erased_head,first_token;rewrite (proj1 (ancestors_exact _ _ (length xs) _ _ _ _ R ltac:(lia)));exact H.
Qed.
Definition rank_before xs D p:=let f:=child xs p in
  let beta_at b v:=match raw_head xs b with universe r=>Some r|zero_index=>rank_of (erased_head xs v)|other=>None end in
  match tag_at xs p with
  |Some (eSort _)=>Some 0
  |Some (eVar k)=>if k <? levels RAMAncestors.binding xs p then rank_of (erased_head xs (S (binder xs p k))) else None
  |Some (eGlobal j)=>rank_of (raw_head xs (statement_pos D j))
  |Some eApp=>beta_at (f 1) (f 3)
  |Some eCast=>rank_of (erased_head xs (f 1))
  |Some (eUse i)=>let u:=statement_pos D i in if is_pi xs u then beta_at (child xs u 1) (f 0) else None
  |_=>None end.
Lemma root_beta b v : head_rank (beta b v)=match head_of b with universe r=>Some r|zero_index=>rank_of (head_of v)|other=>None end.
Proof. destruct b;try destruct k;try destruct v;try destruct k;reflexivity. Qed.
Lemma as_rank t:rank_of (head_of t)=is_rank t.
Proof. destruct t;try destruct k;reflexivity. Qed.
