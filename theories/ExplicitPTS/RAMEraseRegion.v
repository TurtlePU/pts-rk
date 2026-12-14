From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParallelFrame
  RAMParents RAMAncestors RAMScopeFields PRAMScan CompactRecords RecordRequests RankLayout.
Import ListNotations.

Definition owner xs:=jump (edge_attr component xs) (scan_depth (length xs)).
Lemma link_le xs i : edge_attr component xs i<=i.
Proof.
  unfold edge_attr; destruct (i=?0);[lia|];destruct (nth_error xs (parents xs i)) as [[[t|] stop]|];try lia.
  destruct (retains _ _ _ _ _);auto using parent_in_range.
Qed.
Lemma owner_le xs i : owner xs i<=i.
Proof.
  unfold owner;rewrite jumping;generalize (2^scan_depth (length xs));intro k;revert i;
    induction k;intros;cbn [steps];[lia|eapply Nat.le_trans;[apply IHk|apply link_le]].
Qed.
Lemma inherit_owner xs i p : i<length xs -> p<i -> edge_attr component xs i=p ->owner xs i=owner xs p.
Proof.
  intros I P E; destruct (rooted _ (link_le xs) p) as [r [k [K R]]].
  pose proof (proj1 (ancestors_exact _ _ (length xs) _ _ _ _ R ltac:(lia))) as U.
  rewrite <-E in R;pose proof (proj1 (ancestors_exact _ _ (length xs) _ _ _ _ (upstream _ _ i _ _ _ R) ltac:(lia))) as V.
  unfold owner;congruence.
Qed.
Lemma own_root xs j : j<length xs->edge_attr component xs j=j ->owner xs j=j.
Proof. intros B E;exact (proj1 (ancestors_exact _ _ (length xs) _ _ _ _ (stationary _ _ _ E eq_refl) ltac:(lia))). Qed.
Lemma child_owner xs p x i : framed_region xs -> shape x -> placed xs p x ->i<length (children_of x)->
  let j:=position p x i in owner xs j=if retained_child (top x) i then owner xs p else j.
Proof.
  intros F A X I;cbn zeta;destruct (canonical_children _ _ _ F A X i I) as [_ [_ [_ E]]].
  assert (J:p<position p x i<length xs).
  { pose proof (located_size _ _ _ X) as B;destruct x;cbn [children_of length] in I;[lia|..].
    all: repeat (destruct i as [|i];[idtac|cbn in I;try lia]);
    unfold position;cbn [children_of nth starts nodes] in *;
    try pose proof (nonempty_size x);try pose proof (nonempty_size x1);try pose proof (nonempty_size x2);try pose proof (nonempty_size x3);try pose proof (nonempty_size x4);lia. }
  destruct (retained_child (top x) i); [apply inherit_owner|apply own_root];lia || assumption.
Qed.

Definition gate {A} (b:bool) (x:list A):=if b then x else [].
Fixpoint pruned {A} (emit:nat->tag->list A) p x : list A:=
  let t:=top x in let child:= fun i j=>fun v=>gate (retained_child t i) (pruned emit j v) in
  emit p t ++ match x with leaf _=>[]|unary _ a=>child 0 (S p) a
  |binary _ a b=>child 0 (S p) a++child 1 (S p+nodes a) b
  |ternary _ a b c=>child 0 (S p) a++child 1 (S p+nodes a) b++child 2 (S p+nodes a+nodes b) c
  |quaternary _ a b c d=>child 0 (S p) a++child 1 (S p+nodes a) b++
     child 2 (S p+nodes a+nodes b) c++child 3 (S p+nodes a+nodes b+nodes c) d end.
Definition region {A} xs (emit:nat->tag->list A) g p n:=flat_map (fun j=>
  if owner xs j =? g then match tag_at xs j with Some t=>emit j t|None=>[] end else []) (seq p n).
Lemma region_add {A} xs (emit:nat->tag->list A) g p a b:
  region xs emit g p (a+b)=region xs emit g p a++region xs emit g (p+a) b.
Proof. unfold region;now rewrite seq_app,flat_map_app. Qed.
Lemma region_one {A} xs (emit:nat->tag->list A) g p n x:placed xs p x ->
  region xs emit g p (S n)=gate (owner xs p=?g) (emit p (top x))++region xs emit g (S p) n.
Proof. intro X; unfold region,gate; cbn [seq flat_map];destruct (owner xs p=?g); auto; now rewrite (known_tag _ _ _ X). Qed.
Lemma gate_app A b (u v:list A): gate b (u++v)=gate b u++gate b v.
Proof. destruct b;reflexivity. Qed.
Lemma child_gate A g p j own (b:bool) (u:list A) : g<=p<j ->
  gate ((if b then own else j)=?g) u = gate (own=?g) (gate b u).
Proof. intros B;destruct b;unfold gate;rewrite ?(proj2 (Nat.eqb_neq j g) ltac:(lia));destruct (own=?g);reflexivity. Qed.
Theorem selected {A} xs (emit:nat->tag->list A) x: forall p g,framed_region xs ->shape x->placed xs p x->g<=p->
  region xs emit g p (nodes x)=gate (owner xs p=?g) (pruned emit p x).
Proof.
  induction x;intros p g F K X B;pose proof (child_owner _ _ _ 0 F K X) as C0;
  pose proof (child_owner _ _ _ 1 F K X) as C1; pose proof (child_owner _ _ _ 2 F K X) as C2;
  pose proof (child_owner _ _ _ 3 F K X) as C3;
  pose proof (children_placed _ _ _ X) as C;
  cbn [children_of situated] in C;repeat match type of C with _ /\ _=>destruct C as [? C] end;
  cbn [shape] in K; repeat match type of K with _ /\ _=>destruct K as [? K] end;
  cbn [nodes];rewrite (region_one _ _ _ _ _ _ X); cbn [pruned top];rewrite !gate_app;
  repeat rewrite region_add;rewrite ?Nat.add_assoc.
  all: repeat match goal with
    | H:forall _ _,_,Y:placed ?arr ?q ?x,K:shape ?x |- context[region ?arr ?em ?g ?q (nodes ?x)] =>
      rewrite (H q g F K Y ltac:(lia))
    end.
  all: repeat match goal with
    | H: ?i<length (children_of ?x) ->_ |- _ =>
       first [specialize (H ltac:(cbn [children_of length];lia));cbn zeta in H;unfold position in H;cbn [children_of starts nth top] in H;rewrite H | clear H]
    end.
  all: repeat rewrite child_gate with (p:=p) by lia;rewrite ?app_assoc;try reflexivity.
  unfold region,gate;cbn [seq flat_map];destruct (owner xs p=?g);reflexivity.
Qed.
