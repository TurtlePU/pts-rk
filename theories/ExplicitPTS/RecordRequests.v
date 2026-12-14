From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMAncestors
  Paths ClosedTarget CompactViews CompactMachine CompactScope CompactRecords MarkedCursor ParallelJudgments.
Import ListNotations.

(** The operands of a local check are addresses in the input, plus a tag.
    A virtual product takes two addresses and adds one token to its two ranges. *)
Inductive base := raw_at (p:nat) | erased_at (p:nat) | known_rank (r:nat).
Inductive formula := single (x:base) | virtual_product (a b:base).
Inductive view := missing | literal (x:formula) | weakened (k:nat) (x:base) | applied (b arg:base)
  | component_rank (p:nat).
Inductive demand := sort_test (p:nat) | type_test (p:nat) (o:origin) (t:formula)
  | equality (x:base) (t:base) | path_test (l r:nat) | impossible.
Record indices := Indices { local_type:nat->base; statement_pos:nat->nat }.
Record arrays := Arrays { ordinary:nat->tree; erased:nat->tree; paths:nat->prepared_path }.
Definition fetch a ptr := match ptr with raw_at p=>ordinary a p|erased_at p=>erased a p|known_rank r=>rank r end.
Definition value a f := match f with single ptr=>fetch a ptr|virtual_product x y=>ClosedTarget.node prod_tag (fetch a x) (fetch a y) end.
Definition contents a (ranks:nat->option nat) v := match v with missing=>None|literal f=>Some (plain (value a f))
  | weakened k x=>Some (displaced k (fetch a x))|applied b x=>Some (beta (fetch a b) (fetch a x))
  | component_rank p=>rank_view (ranks p) end.

Definition tag_at xs p := match nth_error xs p with Some w=>Framing.code w|None=>None end.
Definition child xs p i := Nat.iter i (ends xs) (S p).
Definition is_pi xs p:=tags xs p=?opcode rPi.
Definition source xs D p := let f:=child xs p in
  match tag_at xs p with
  | Some (eVar k) => if k <? levels RAMAncestors.binding xs p then weakened (S k) (local_type D p) else missing
  | Some (eGlobal j)=>weakened (levels RAMAncestors.binding xs p) (raw_at (statement_pos D j))
  | Some (eSort _)=>literal (single (known_rank 0))
  | Some ePi=>component_rank p
  | Some eLam=>literal (virtual_product (erased_at (f 0)) (raw_at (f 1)))
  | Some eApp=>applied (raw_at (f 1)) (erased_at (f 3))
  | Some eCast=>literal (single (erased_at (f 1)))
  | Some (eUse i)=>let u:=statement_pos D i in
    if is_pi xs u then applied (raw_at (child xs u 1)) (erased_at (f 0)) else missing
  | _=>missing end.
Definition at_node xs D p := let f:=child xs p in
  match tag_at xs p with
  | Some eLam=>[sort_test (f 0);type_test (f 2) inline_field (single (raw_at (f 1)))]
  | Some eApp=>[type_test (f 2) inline_field (virtual_product (raw_at (f 0)) (raw_at (f 1)));
                type_test (f 3) inline_field (single (raw_at (f 0)))]
  | Some eCast=>[sort_test (f 1);type_test (f 0) inline_field (single (raw_at (child xs (f 2) 0)));
       equality (erased_at (f 1)) (raw_at (child xs (f 3) 0));path_test (f 2) (f 3)]
  | Some (eUse i)=>let u:=statement_pos D i in if is_pi xs u then
       [type_test (f 0) (statement_field i) (single (raw_at (child xs u 0)))] else [impossible]
  | Some Framing.entry=>[type_test (f 1) inline_field (single (raw_at (f 2)))]
  | _=>[] end.
Lemma bounded_fanout xs D p : length (at_node xs D p)<=4.
Proof. unfold at_node;destruct (tag_at xs p) as [t|];[destruct t|];try destruct (is_pi _ _);cbn;lia. Qed.

Fixpoint erase c := match c with
  | occurrence t=>t | sort_code r=>rank r |product_code a b=>ClosedTarget.node prod_tag (erase a) (erase b)
  | lambda_code a _ b=>ClosedTarget.node lam_tag (erase a) (erase b)
  | application_code _ _ f a=>ClosedTarget.node app_tag (erase f) (erase a)
  | cast_code t _ _ _=>erase t |use_code i a=>ClosedTarget.node app_tag (symbol i) (erase a) end.
Lemma erased_plan c : forall h L G, erasure (plan_code c h L G)=erase c.
Proof.
  induction c;intros;cbn [plan_code erasure erase];rewrite ?IHc1,?IHc2;try reflexivity.
  destruct (G id) as [r|j|k|o A B];try destruct o;cbn [erasure];now rewrite IHc.
Qed.
Lemma known_tag xs p x : placed xs p x -> tag_at xs p=Some (top x).
Proof. intro X;unfold tag_at;now rewrite (located_head _ _ _ X). Qed.
Lemma ordinary_pi xs p t : placed xs p (raw_node t) ->
  is_pi xs p=match t with ClosedTarget.node prod_tag _ _=>true|_=>false end.
Proof. intro X;unfold is_pi,tags;rewrite (located_head _ _ _ X);destruct t;try destruct o;reflexivity. Qed.
Lemma child_sequence xs s ts : situated xs s ts -> forall i,i<length ts -> Nat.iter i (ends xs) s=nth i (starts s ts) 0.
Proof.
  revert s;induction ts;intros s C [|i] I;cbn [length] in I;try lia;[reflexivity|].
  destruct C as [X C];rewrite Nat.iter_succ_r,(located_end _ _ _ X);apply IHts;auto with arith.
Qed.
Lemma physical_child xs p x i : placed xs p x -> i<length (children_of x) -> child xs p i=position p x i.
Proof. intros X I;apply child_sequence;auto using children_placed. Qed.
Lemma located_child xs p x i y : placed xs p x -> nth_error (children_of x) i=Some y -> placed xs (child xs p i) y.
Proof.
  intros X I;unfold child;pose proof (children_placed _ _ _ X) as C;revert I C;generalize (S p) as s;
  generalize (children_of x) as ts;intro ts;revert i;induction ts;intros [|i] s I C;cbn in I;try discriminate;
    destruct C as [H C];[now injection I as <-|rewrite Nat.iter_succ_r,(located_end _ _ _ H);eauto].
Qed.
Definition reads_raw xs a := forall p t,placed xs p (raw_node t) -> ordinary a p=t.
Definition reads_proofs xs a := forall p c,placed xs p (proof_node c) -> (exists g h,scoped_code g h c=true) -> erased a p=erase c.
Definition reads_paths xs a:=forall p l,placed xs p (trail_node l) -> paths a p=l.
Definition name_only c:=forall nm,c=occurrence nm -> (exists i,nm=index i) \/ (exists i,nm=symbol i).
Lemma valid_name g h c : scoped_code g h c=true -> name_only c.
Proof. intros H nm ->;destruct nm;cbn [scoped_code scoped_name] in *;try discriminate;eauto. Qed.
Definition returns_rank (ranks:nat->option nat) p q:=ranks p=rank_value (rank_expression q).
Definition holds_global xs D g G := forall j,j<g -> placed xs (statement_pos D j) (raw_node (G j)).
Definition holds_local a D p h L c := forall k,c=occurrence (index k) -> k<h -> fetch a (local_type D p)=L (h-S k).
Definition direct_agreement xs D a ranks p h L G c :=
  contents a ranks (source xs D p)=materialize (classifier (plan_code c h L G)).
Lemma borrowed_at xs D a ranks p g h L G c :
  reads_raw xs a -> reads_proofs xs a -> holds_global xs D g G -> holds_local a D p h L c ->
  scoped_code g h c=true -> placed xs p (proof_node c) -> levels RAMAncestors.binding xs p=h ->
  (forall u v,c=product_code u v -> returns_rank ranks p (classifier (plan_code c h L G))) ->
  direct_agreement xs D a ranks p h L G c.
Proof.
  intros R E Glob Loc Sc X Depth RK;unfold direct_agreement,source;rewrite (known_tag _ _ _ X).
  destruct c;cbn [proof_node top plan_code classifier materialize] in *.
  - destruct name;cbn [scoped_code scoped_name] in Sc;try discriminate;cbn [raw_node proof_node top contents fetch read_occ];rewrite Depth.
    +
      rewrite R;[reflexivity|apply Glob;now apply Nat.ltb_lt].
    + destruct (Nat.ltb_spec0 k h);cbn [contents];[rewrite (Loc k eq_refl l);reflexivity|reflexivity].
  - reflexivity.
  - unfold returns_rank in RK;specialize (RK c1 c2 eq_refl);cbn [contents];now rewrite RK.
  - cbn [contents value fetch];rewrite R with (t:=B),E with (c:=c1),erased_plan;try reflexivity;
    try solve [eapply (located_child _ _ _ _ _ X);reflexivity].
    exists g,h;cbn [scoped_code] in Sc;intuition idtac;apply andb_true_iff in Sc as [Sc _];now apply andb_true_iff in Sc as [Sc _].
  - cbn [contents value fetch];rewrite R with (t:=B),E with (c:=c2),erased_plan;try reflexivity;
    try solve [eapply (located_child _ _ _ _ _ X);reflexivity].
    exists g,h;cbn [scoped_code] in Sc;now apply andb_true_iff in Sc as [_ Sc].
  - cbn [contents value fetch];rewrite E with (c:=c2),erased_plan;try reflexivity;
    try solve [eapply (located_child _ _ _ _ _ X);reflexivity].
    exists g,h;cbn [scoped_code] in Sc;repeat rewrite andb_true_iff in Sc;tauto.
  - cbn [scoped_code] in Sc;apply andb_true_iff in Sc as [J V];apply Nat.ltb_lt in J.
    pose proof (Glob id J) as U;rewrite (ordinary_pi _ _ _ U);destruct (G id) as [r|j|k|o A B];try destruct o;try reflexivity.
    cbn [contents value fetch classifier materialize];rewrite R with (t:=B),E with (c:=c),erased_plan;try reflexivity;
    try solve [eapply (located_child _ _ _ _ _ X);reflexivity|eapply (located_child _ _ _ _ _ U);reflexivity].
    now exists g,h.
Qed.
