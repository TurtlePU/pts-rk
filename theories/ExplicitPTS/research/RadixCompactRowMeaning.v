From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Sorting.Permutation Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors RAMDeclarations RAMScopeLanes Paths TheoremFile ClosedTarget CompactViews CompactMachine CompactScope CompactRecords MarkedCursor ParallelJudgments RecordRequests RecordDecision FieldChecks FileDecision FileBindings FileClass.
Import ListNotations.
Set Implicit Arguments.
Definition key:Type:=(tree*tree*tree)%type.
Definition mark(v:option borrowed)(t:tree):option key:=match v with Some(beta b a)=>Some(b,a,t)|_=>None end.
Definition type_mark o(v:option borrowed)t:=match o with inline_field=>None|statement_field _=>mark v t end.
Definition readback r:=match r with wants_type q at_ t=>type_mark at_(materialize q)t|_=>None end.
Definition observation r:=(bit_of r,readback r).
Definition demand xs D a d:=(RecordDecision.test xs D a(read_rank xs D a)d,
 match d with type_test p at_ t=>type_mark at_(contents a(read_rank xs D a)(source xs D p))(value a t)|_=>None end).
Lemma site xs D a g G:framed_region xs->reads_raw xs a->reads_proofs xs a->reads_paths xs a->holds_global xs D g G->
 forall c p h L,environment xs a D p h L c->scoped_code g h c=true->placed xs p(proof_node c)->
 map(demand xs D a)(at_node xs D p)=map observation(local_requests c h L G).
Proof.
  intros F R E P Glob c p h L Env Scope X.
  assert (Field:forall i y, nth_error (children_of (proof_node c)) i=Some y -> placed xs (child xs p i) y)
    by (intros;eapply located_child;eauto).
  assert (Agree:forall i y b M, nth_error (children_of (proof_node c)) i=Some (proof_node y) ->
    environment xs a D (child xs p i) b M y -> scoped_code g b y=true ->
    contents a (read_rank xs D a) (source xs D (child xs p i))=materialize (classifier (plan_code y b M G)))
    by (intros;eapply (descriptor_agreement _ _ _ _ g);eauto).
  unfold at_node;rewrite (known_tag _ _ _ X);destruct c;cbn [proof_node top local_requests];
    cbn [environment] in Env;cbn [scoped_code] in Scope;repeat rewrite andb_true_iff in Scope.
  1:destruct name;reflexivity.
  1,2:reflexivity.
  all: repeat match type of Env with _ /\ _=>destruct Env as [? Env] end.
  all: try match goal with J:(?i <? ?gg)=true /\ _ |- _ =>
      destruct J as [J V];apply Nat.ltb_lt in J;let U:=fresh in pose proof (Glob i J) as U;
      rewrite (ordinary_pi _ _ _ U);destruct (G i) as [r|k|z|o A B];try destruct o end.
  all: cbn [map];try reflexivity;unfold observation,demand;cbn [readback mark type_mark test value fetch bit_of materialize];try reflexivity;
    repeat match goal with
    | |-context[demand_rank (contents _ _ (source _ _ (child _ _ ?i)))] =>
        let y:=match goal with H:environment _ _ _ (child _ _ i) _ _ ?y |- _=>constr:(y) end in
        rewrite (Agree i y _ _ eq_refl ltac:(eassumption) ltac:(tauto)),<-rank_shape
    | |-context[contents _ _ (source _ _ (child _ _ ?i))] =>
        let y:=match goal with H:environment _ _ _ (child _ _ i) _ _ ?y |- _=>constr:(y) end in
        rewrite (Agree i y _ _ eq_refl ltac:(eassumption) ltac:(tauto))
    end.
  all: try solve [repeat match goal with
    | |-context[ordinary ?aa (child ?arr (child ?arr ?pp ?u) 0)] =>
       let tr:=match u with 2=>constr:(l)|3=>constr:(r) end in
       rewrite (R _ (fst tr) (located_child _ _ _ 0 _ (Field u (trail_node tr) eq_refl) eq_refl))
    | |-context[ordinary ?aa (child ?arr ?pp ?u)] =>
      first [rewrite (R _ B (Field u (raw_node B) eq_refl)) |rewrite (R _ A (Field u (raw_node A) eq_refl))]
    | |-context[paths ?aa (child ?arr ?pp ?u)] =>
      first [rewrite (P _ l (Field u (trail_node l) eq_refl))|rewrite (P _ r (Field u (trail_node r) eq_refl))]
    | |-context[erased ?aa (child ?arr ?pp 1)] =>rewrite (E _ c2 (Field 1 (proof_node c2) eq_refl) (ex_intro _ g (ex_intro _ h ltac:(tauto))))
    | U:placed ?arr ?u (raw_node (ClosedTarget.node prod_tag ?A ?B)) |-context[ordinary ?aa (child ?arr ?u 0)] =>
       rewrite (R _ A (located_child _ _ _ 0 _ U eq_refl))
    end;reflexivity].
  pose proof (Field 2 (trail_node l) eq_refl) as U;pose proof (Field 3 (trail_node r) eq_refl) as V.
  rewrite (P _ _ U),(P _ _ V),(R _ _ (located_child _ _ _ 0 (raw_node (fst l)) U eq_refl)),
    (R _ _ (located_child _ _ _ 0 (raw_node (fst r)) V eq_refl)).
  assert (W:exists j k,scoped_code j k c2=true) by (exists g,h;tauto).
  now rewrite (E _ c2 (Field 1 (proof_node c2) eq_refl) W).
Qed.
