From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors
  Paths ClosedTarget CompactViews CompactMachine CompactScope CompactRecords MarkedCursor ParallelJudgments RecordRequests RecordDecision.
Import ListNotations.

Definition local_requests c h L G :=
  let q c h L:=classifier (plan_code c h L G) in match c with
  | lambda_code a B b=>[wants_rank (q a h L);wants_type (q b (S h) (store L h (erase a))) inline_field B]
  | application_code A B f a=>[wants_type (q f h L) inline_field (ClosedTarget.node prod_tag A B);wants_type (q a h L) inline_field A]
  | cast_code t d l r=>[wants_rank (q d h L);wants_type (q t h L) inline_field (fst l);
    wants_type (descriptor inline_field (Some (plain (erase d)))) inline_field (fst r);check_paths l r]
  | use_code i a=>match G i with ClosedTarget.node prod_tag A _=>[wants_type (q a h L) (statement_field i) A]|_=>[check_bit false] end
  | _=>[] end.
Definition inherited c h L G:=let ok c h L:=forallb bit_of (obligations (plan_code c h L G)) in
  match c with product_code x y|lambda_code x _ y=>ok x h L && ok y (S h) (store L h (erase x))
    |application_code _ _ x y|cast_code x y _ _=>ok x h L && ok y h L |use_code _ x=>ok x h L|_=>true end.
Lemma distribute c h L G : forallb bit_of (obligations (plan_code c h L G)) =
  forallb bit_of (local_requests c h L G) && inherited c h L G.
Proof.
  destruct c;cbn [inherited local_requests plan_code obligations];rewrite ?erased_plan;try destruct (G id) as [r|j|k|o A B];try destruct o;
    cbn [obligations forallb bit_of];rewrite ?forallb_app;rewrite ?andb_true_r;repeat rewrite <-andb_assoc;reflexivity.
Qed.
Definition physical_bit xs D a := at_record xs D a (read_rank xs D a).
Lemma node_test xs D a g G :
  framed_region xs -> reads_raw xs a -> reads_proofs xs a -> reads_paths xs a -> holds_global xs D g G ->
  forall c p h L,environment xs a D p h L c -> scoped_code g h c=true -> placed xs p (proof_node c) ->
  physical_bit xs D a p=forallb bit_of (local_requests c h L G).
Proof.
  intros F R E P Glob c p h L Env Scope X.
  assert (Field:forall i y, nth_error (children_of (proof_node c)) i=Some y -> placed xs (child xs p i) y)
    by (intros;eapply located_child;eauto).
  assert (Agree:forall i y b M, nth_error (children_of (proof_node c)) i=Some (proof_node y) ->
    environment xs a D (child xs p i) b M y -> scoped_code g b y=true ->
    contents a (read_rank xs D a) (source xs D (child xs p i))=materialize (classifier (plan_code y b M G)))
    by (intros;eapply (descriptor_agreement _ _ _ _ g);eauto).
  unfold physical_bit,at_record,at_node;rewrite (known_tag _ _ _ X);destruct c;cbn [proof_node top local_requests];
    cbn [environment] in Env;cbn [scoped_code] in Scope;repeat rewrite andb_true_iff in Scope.
  1:destruct name;reflexivity.
  1,2:reflexivity.
  all: repeat match type of Env with _ /\ _=>destruct Env as [? Env] end.
  all: try match goal with J:(?i <? ?gg)=true /\ _ |- _ =>
      destruct J as [J V];apply Nat.ltb_lt in J;let U:=fresh in pose proof (Glob i J) as U;
      rewrite (ordinary_pi _ _ _ U);destruct (G i) as [r|k|z|o A B];try destruct o end.
  all: cbn [forallb test value fetch bit_of materialize];try reflexivity;
    repeat match goal with
    | |-context[demand_rank (contents _ _ (source _ _ (child _ _ ?i)))] =>
        let y:=match goal with H:environment _ _ _ (child _ _ i) _ _ ?y |- _=>constr:(y) end in
        rewrite (Agree i y _ _ eq_refl ltac:(eassumption) ltac:(tauto)),<-rank_shape
    | |-context[demand_value (contents _ _ (source _ _ (child _ _ ?i))) _] =>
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
