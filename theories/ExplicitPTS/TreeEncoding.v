From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors RAMDeclarations
  Paths Judgment ClosedTarget Projection MarkedCursor CompactMachine CompactScope RAMScope RAMCode RAMTree CompactRecords RecordRequests FileBindings
  RecordContents TreePlan TreeSpine.
Import ListNotations.

Fixpoint forward ds:=match ds with vacant=>[]|add ds c=>forward ds++[c] end.
Fixpoint original_context ds:=match ds with vacant=>RAMInput.leaf cEmpty|add ds c=>binary cExtend (original_context ds) (proof_node c) end.
Definition original q:=ternary Framing.judgment (original_context (RAMCode.declarations q)) (proof_node (RAMCode.proof q)) (CompactRecords.raw_node (target q)).
Definition scratch q:=library_node (next_entry empty_lib (nest (forward (RAMCode.declarations q)) (RAMCode.proof q)) (target q)).
Lemma context_plan ds :fold_left append_domain (forward ds) (Telescope 0 blank_bank [])=plan_decls ds.
Proof. induction ds;cbn [forward plan_decls];[reflexivity|now rewrite fold_left_app,IHds]. Qed.
Lemma context_height ds :TreePlan.height (plan_decls ds)=length (forward ds).
Proof. induction ds;cbn [forward plan_decls TreePlan.height];rewrite ?length_app;cbn;lia. Qed.
Lemma nested_size ds e :nodes (proof_node (nest ds e))=
  nodes (proof_node e)+fold_right (fun c z=>S (nodes (proof_node c))+z) 0 ds.
Proof. induction ds;cbn [nest proof_node nodes fold_right];lia. Qed.
Lemma sum_tail cs tail : fold_right (fun c z=>S (nodes (proof_node c))+z) tail cs=
  fold_right (fun c z=>S (nodes (proof_node c))+z) 0 cs+tail.
Proof. induction cs;cbn [fold_right];lia. Qed.
Lemma context_size ds:nodes (original_context ds)=
  S (fold_right (fun c z=>S (nodes (proof_node c))+z) 0 (forward ds)).
Proof.
  induction ds;cbn [original_context forward nodes fold_right];auto;rewrite IHds,fold_right_app;cbn [fold_right].
  rewrite (sum_tail (forward ds) (S (nodes (proof_node a))+0));lia.
Qed.
Theorem scratch_size q:nodes (scratch q)=nodes (original q).
Proof. destruct q;unfold scratch,original;cbn [library_node nodes RAMCode.target RAMCode.proof RAMCode.declarations];rewrite nested_size,context_size;lia. Qed.
Lemma raw_is_local {n} (t:Syntax.Term nat n):CompactRecords.raw_node (prefix_tree t)=RAMScope.raw_node t.
Proof. induction t;cbn [prefix_tree RAMScope.raw_node CompactRecords.raw_node];congruence. Qed.
Lemma arrows_local {n} (l:list (nat*Syntax.Term nat n)):arrows_node (local_steps l)=RAMScope.steps_node l.
Proof. induction l as [|[p t] ts IH];cbn [local_steps steps_node arrows_node map fst snd];auto;now rewrite raw_is_local,<-IH. Qed.
Lemma trail_local {n} (p:Paths.path n):trail_node (local_path p)=RAMScope.path_node p.
Proof. destruct p;unfold trail_node,local_path,RAMScope.path_node;cbn [fst snd Paths.start Paths.arrows];now rewrite raw_is_local,arrows_local. Qed.
Lemma proof_is_local {n} (e:explicit n):proof_node (local_code e)=explicit_node e.
Proof. induction e;cbn [proof_node local_code explicit_node local_index];rewrite ?IHe1,?IHe2,?raw_is_local,?trail_local;reflexivity. Qed.
Lemma context_is_local {n} (D:context n):original_context (local_decls D)=context_node D.
Proof. induction D;cbn [original_context context_node local_decls];congruence || now rewrite IHD,proof_is_local. Qed.
Theorem claim_is_local q:original (local_claim q)=claim_node q.
Proof. destruct q;unfold original;cbn [local_claim claim_node RAMCode.declarations RAMCode.proof RAMCode.target];now rewrite context_is_local,proof_is_local,raw_is_local. Qed.
Lemma scope_raw {n} (t:Syntax.Term nat n):scoped_tree 0 n (prefix_tree t)=true.
Proof. induction t;cbn [scoped_tree prefix_tree scoped_name under];rewrite ?IHt1,?IHt2;try reflexivity;apply Nat.ltb_lt,CompactRefinement.index_lt. Qed.
Lemma scope_local_path {n} (p:Paths.path n):scoped_path 0 n (local_path p)=true.
Proof. destruct p as [t ts];unfold scoped_path,local_path;cbn;rewrite scope_raw;induction ts as [|[i x] ts IH];cbn [local_steps map fst snd forallb];[reflexivity|now rewrite scope_raw,IH]. Qed.
Lemma scope_local {n} (e:explicit n):scoped_code 0 n (local_code e)=true.
Proof.
  induction e;cbn [scoped_code local_code local_index scoped_name];rewrite ?IHe1,?IHe2,?scope_raw,?scope_local_path;try reflexivity;
    apply Nat.ltb_lt,CompactRefinement.index_lt.
Qed.
Lemma scope_nested D : forall n (G:context n),D=local_decls G ->forall e,scoped_code 0 n e=true ->
  scoped_code 0 0 (nest (forward D) e)=true.
Proof.
  intros n G;revert D;induction G;intros D -> body V;cbn [local_decls forward];auto;
    assert (Append:forall ds tail v,nest (ds++tail) v=nest ds (nest tail v)) by
      (induction ds;intros;cbn;congruence).
  rewrite Append;apply (IHG _ eq_refl);cbn [nest scoped_code];now rewrite scope_local,V.
Qed.
Definition initial:=Telescope 0 blank_bank [].
Definition spine_at k xs q a:=TreeSpine.physical xs (file_indices xs k) a (child xs 0 1)
  (length (forward (RAMCode.declarations q))) (child xs 0 2).
Theorem scratch_decision_at k {n} (G:context n) e T :
  let q:=local_claim (sequent G e T) in let xs:=emit 0 (scratch q) [] in
  forall a,reads_raw xs a ->reads_proofs xs a ->reads_paths xs a ->
  (spine_at k xs q a=true <-> Judgment.judgment G e T).
Proof.
  intros q xs a R E P;set (ds:=forward (local_decls G));set (c:=local_code e).
  assert (W:placed xs 0 (scratch q)) by (now exists []).
  assert (Form:shape (scratch q)) by apply (proj2 (file_form _)).
  assert (F:framed_region xs).
  { apply every_record with (k:=Framing.library);apply framing_exact;exists (0+nodes (scratch q));
    apply (emit_parses _ Form 0 []). }
  pose proof (located_child _ _ _ 1 (proof_node (nest ds c)) W eq_refl) as X;
    pose proof (located_child _ _ _ 2 (CompactRecords.raw_node (prefix_tree T)) W eq_refl) as Z.
  pose proof (slot_child _ _ _ 1 [] F Form W (no_slots xs) ltac:(cbn;lia)) as S.
  assert (V:scoped_code 0 0 (nest ds c)=true) by (apply (scope_nested _ _ G eq_refl c);apply scope_local).
  pose proof (spine_checks xs (file_indices xs k) a ds c (child xs 0 2) (prefix_tree T) F R E P (fun _=>eq_refl) Z
    (child xs 0 1) [] initial eq_refl S (no_bindings a) X V) as A.
  change (spine_at k xs q a && true=true <->body_value (fold_left append_domain ds initial) c (prefix_tree T)=true) in A.
  rewrite andb_true_r in A;rewrite A;unfold ds,initial;rewrite context_plan;
  change (forallb ParallelJudgments.bit_of (demands q)=true <->Judgment.judgment G e T).
  rewrite <-tree_independence;unfold q;rewrite decision_exact;apply Checker.verify_spec.
Qed.

Definition spine_value:=spine_at 0.
Theorem scratch_decision {n} (G:context n) e T :
  let q:=local_claim (sequent G e T) in let xs:=emit 0 (scratch q) [] in
  forall a,reads_raw xs a ->reads_proofs xs a ->reads_paths xs a ->
  (spine_value xs q a=true <-> Judgment.judgment G e T).
Proof. apply scratch_decision_at. Qed.
