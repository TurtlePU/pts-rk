From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors
  Paths ClosedTarget CompactViews CompactMachine CompactScope CompactRecords MarkedCursor ParallelJudgments RankLayout RecordRequests RecordDecision FieldChecks.
Import ListNotations.

Section Positions.
Variable xs:list record.
Variable b:nat->bool.
Definition field_checked p t i:=every b (child xs p i) (nodes t).
Lemma leaf_check p t : every b p (nodes (RAMInput.leaf t)) <-> b p=true.
Proof. unfold every;cbn [nodes];split;[intro A;apply A;lia|intros A i I;replace i with p by lia;exact A]. Qed.
Lemma join_check p x : placed xs p x -> every b p (nodes x) <->
  b p=true /\ forall i t,nth_error (children_of x) i=Some t -> field_checked p t i.
Proof.
  intro X;rewrite fields_extent,interval_first;apply and_iff_compat_l;unfold field_checked,child.
  pose proof (children_placed _ _ _ X) as C;revert C;generalize (S p) as s;generalize (children_of x) as ts;intro ts;induction ts;intros s C.
  - cbn [extent];unfold every;split;[intros _ [|i] t H;discriminate|lia].
  - destruct C as [A C];cbn [extent];rewrite interval_join,(IHts _ C);split.
    + intros [U V] [|i] t E;cbn [nth_error] in E;[injection E as <-;exact U|rewrite Nat.iter_succ_r,(located_end _ _ _ A);auto].
    + intro W;split;[apply (W 0 a eq_refl)|];intros i t I;specialize (W (S i) t I);rewrite Nat.iter_succ_r,(located_end _ _ _ A) in W;exact W.
Qed.
Lemma two p t x y : placed xs p (binary t x y) -> every b p (nodes (binary t x y)) <->
  b p=true /\ field_checked p x 0 /\ field_checked p y 1.
Proof. intros X;rewrite join_check by auto;apply and_iff_compat_l;split;
  [intro A;split;[apply (A 0 x)|apply (A 1 y)];reflexivity|intros [A B] [|[|i]] z H;try (destruct i;discriminate);injection H as <-;assumption]. Qed.
Lemma one p t x : placed xs p (unary t x) -> every b p (nodes (unary t x)) <-> b p=true /\ field_checked p x 0.
Proof. intros X;rewrite join_check by auto;apply and_iff_compat_l;split;[intro A;apply (A 0 x);reflexivity|intros A [|i] y H;[injection H as <-;auto|destruct i;discriminate]]. Qed.
Lemma three p t x y z : placed xs p (ternary t x y z) -> every b p (nodes (ternary t x y z)) <->
 b p=true /\ field_checked p x 0 /\ field_checked p y 1 /\ field_checked p z 2.
Proof. intros X;rewrite join_check by auto;apply and_iff_compat_l;split;
  [intro A;repeat split;[apply (A 0 x)|apply (A 1 y)|apply (A 2 z)];reflexivity|intros [K [M N]] [|[|[|i]]] u H;try (destruct i;discriminate);injection H as <-;assumption]. Qed.
Lemma four p t x y z v : placed xs p (quaternary t x y z v) -> every b p (nodes (quaternary t x y z v)) <->
 b p=true /\ field_checked p x 0 /\ field_checked p y 1 /\ field_checked p z 2 /\ field_checked p v 3.
Proof. intros X;rewrite join_check by auto;apply and_iff_compat_l;split;
 [intro A;repeat split;[apply (A 0 x)|apply (A 1 y)|apply (A 2 z)|apply (A 3 v)];reflexivity
 |intros [K [M [N O]]] [|[|[|[|i]]]] u H;try (destruct i;discriminate);injection H as <-;assumption]. Qed.
End Positions.

Section Checks.
Variable xs:list record.
Variable D:indices.
Variable a:arrays.
Let b:=physical_bit xs D a.
Lemma trivial_raw t : forall p,placed xs p (raw_node t) -> every b p (nodes (raw_node t)).
Proof.
  induction t;intros p X;try destruct o;pose proof (known_tag _ _ _ X) as V;cbn [raw_node top] in V.
  all: cbn [raw_node] in X |- *.
  all: first [apply leaf_check;unfold b,physical_bit,at_record,at_node;rewrite V;reflexivity
             |apply two with (xs:=xs);[exact X|split;[unfold b,physical_bit,at_record,at_node;rewrite V;reflexivity|]]].
  all: split;unfold field_checked;[apply IHt1|apply IHt2];eapply (located_child _ _ _ _ _ X);reflexivity.
Qed.
Lemma trivial_arrows arrows : forall p,placed xs p (arrows_node arrows) -> every b p (nodes (arrows_node arrows)).
Proof.
  induction arrows as [|[k t] ts IH];intros p X;pose proof (known_tag _ _ _ X) as J;
    cbn [arrows_node] in X |- *;[apply leaf_check|apply two with (xs:=xs);[exact X|]];cbn [arrows_node top] in J;
    unfold b,physical_bit,at_record,at_node at 1;rewrite J;[reflexivity|split;[reflexivity|]];
    split;unfold field_checked;[apply trivial_raw|apply IH];eapply (located_child _ _ _ _ _ X);reflexivity.
Qed.
Lemma trivial_path l p : placed xs p (trail_node l) -> every b p (nodes (trail_node l)).
Proof.
  intro X;pose proof (known_tag _ _ _ X) as J;apply two with (xs:=xs);[exact X|];split;
    [unfold b,physical_bit,at_record,at_node;rewrite J;reflexivity|].
  split;unfold field_checked;[apply trivial_raw|apply trivial_arrows];eapply (located_child _ _ _ _ _ X);reflexivity.
Qed.

Lemma proof_checks g G : framed_region xs -> reads_raw xs a -> reads_proofs xs a -> reads_paths xs a -> holds_global xs D g G ->
  forall c p h L,environment xs a D p h L c -> scoped_code g h c=true -> placed xs p (proof_node c) ->
  (every b p (nodes (proof_node c)) <-> forallb bit_of (obligations (plan_code c h L G))=true).
Proof.
  intros F R E P U;induction c;intros p h L Env Scope X;
    rewrite distribute;pose proof (node_test _ _ _ _ _ F R E P U _ _ _ _ Env Scope X) as H;fold b in H;
    assert (Field:forall i y,nth_error (children_of (proof_node ltac:(match type of X with placed _ _ (proof_node ?c)=>exact c end))) i=Some y -> placed xs (child xs p i) y)
      by (intros;eapply (located_child _ _ _ _ _ X);assumption);
    unfold inherited;cbn [scoped_code] in Scope;repeat rewrite andb_true_iff in Scope;
    cbn [environment] in Env;repeat match type of Env with _ /\ _=>destruct Env as [? Env] end;
    cbn [proof_node] in X |- *;try destruct name;
    first [rewrite leaf_check |rewrite (two _ _ _ _ _ _ X) |rewrite (one _ _ _ _ _ X)
          |rewrite (three _ _ _ _ _ _ _ X) |rewrite (four _ _ _ _ _ _ _ _ X)];
    unfold field_checked;rewrite H;try rewrite andb_true_r;repeat rewrite andb_true_iff;try tauto.
  all: repeat match goal with
    | |-context[every b (child xs ?pp ?i) (nodes (proof_node ?y))] =>
      match goal with IH: forall p h L,environment _ _ _ p h L y -> _, V:environment _ _ _ (child _ _ i) ?h ?L y |- _=>
       rewrite (IH _ h L V ltac:(tauto) (Field i (proof_node y) eq_refl)) end
    | |-context[every b (child xs ?pp ?i) (nodes (raw_node ?y))] =>
       let K:=fresh in pose proof (trivial_raw y _ (Field i (raw_node y) eq_refl)) as K; fold b in K;
         try tauto; let Q:=fresh in assert (Q:every b (child xs pp i) (nodes (raw_node y)) <-> True) by tauto;rewrite Q
    | |-context[every b (child xs ?pp ?i) (nodes (trail_node ?y))] =>
       let K:=fresh in pose proof (trivial_path y _ (Field i (trail_node y) eq_refl)) as K;fold b in K;
         let Q:=fresh in assert (Q:every b (child xs pp i) (nodes (trail_node y)) <-> True) by tauto;rewrite Q
    end;tauto.
Qed.
End Checks.
