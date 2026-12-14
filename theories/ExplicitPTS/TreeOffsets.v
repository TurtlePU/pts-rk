From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMCode RecordRequests
  CompactMachine CompactRecords TreeEncoding TreeSpine.
Import ListNotations.

(** The input spells context constructors from newest to oldest and
    their domains from oldest to newest. In scratch storage each domain
    follows its product header. A copied subtree shifts every end by the
    same offset. *)
Definition raised k r:=Cell (Framing.code r) (limit r+k).
Lemma shift_emit x :forall k p tail,map (raised k) (emit p x tail)=emit (p+k) x (map (raised k) tail).
Proof.
  induction x;intros;cbn [emit map];rewrite ?IHx,?IHx1,?IHx2,?IHx3,?IHx4;
    unfold raised at 1;cbn [Framing.code limit];repeat first [reflexivity|solve [lia]|progress f_equal].
Qed.
Lemma append_emit x:forall p a b,emit p x (a++b)=emit p x a++b.
Proof. induction x;intros;cbn [emit app];repeat first [rewrite IHx|rewrite IHx1|rewrite IHx2|rewrite IHx3|rewrite IHx4];reflexivity. Qed.
Lemma row_in xs p x i:placed xs p x->i<nodes x->nth_error xs (p+i)=nth_error (emit p x []) i.
Proof. intros [tail X] I;rewrite <-nth_error_skipn,X;change (nth_error (emit p x ([]++tail)) i=nth_error (emit p x []) i).
  rewrite append_emit,nth_error_app1 by (rewrite emitted_size;cbn;lia);reflexivity. Qed.
Lemma copied_row src dst p q x i:placed src (q+p) x->placed dst q x->i<nodes x->
  nth_error src (q+p+i)=option_map (raised p) (nth_error dst (q+i)).
Proof. intros A B I;rewrite (row_in _ _ _ _ A I),(row_in _ _ _ _ B I),<-nth_error_map,shift_emit;reflexivity. Qed.
Fixpoint domain_size cs:=match cs with []=>0|c::rest=>nodes (proof_node c)+domain_size rest end.
Definition marker cs j:=2+j+domain_size (firstn j cs).
Lemma domain_app cs ds:domain_size (cs++ds)=domain_size cs+domain_size ds.
Proof. induction cs;cbn [domain_size app];lia. Qed.
Lemma context_extent d:nodes (original_context d)=1+length (forward d)+domain_size (forward d).
Proof. induction d;cbn [original_context forward nodes length domain_size];auto;rewrite length_app,domain_app,IHd;cbn [length domain_size];lia. Qed.
Lemma old_domain xs d : forall p j c,placed xs p (original_context d)->nth_error (forward d) j=Some c->
  let k:=length (forward d)-S j in let src:=ends xs (S (p+k)) in
  placed xs src (proof_node c) /\ src=p+S (length (forward d))+domain_size (firstn j (forward d)).
Proof.
  induction d as [|d IH c];intros p j v X Y;cbn zeta;[destruct j;discriminate|].
  pose proof (children_placed _ _ _ X) as [Older [Domain _]].
  cbn [forward] in Y |- *;set (ds:=forward d) in *;rewrite length_app;cbn [length];set (m:=length ds);fold m.
  set (k:=m+1-S j);set (src:=ends xs (S (p+k))).
  destruct (Nat.lt_ge_cases j m) as [J|J].
  - rewrite nth_error_app1 in Y by exact J;destruct (IH (S p) j v Older Y) as [K D];fold ds m in K,D.
    assert (E:src=ends xs (S ((S p)+(m-S j)))) by (unfold src,k;f_equal;lia);rewrite E.
    split;auto;rewrite D,firstn_app;fold m.
    replace (j-m) with 0 by lia;rewrite app_nil_r;lia.
  - rewrite nth_error_app2 in Y by exact J;fold m in Y;assert (Z:j=m) by (destruct (j-m) eqn:B;[lia|];destruct n;discriminate).
    subst j;change (nth_error [c] (length ds-length ds)=Some v) in Y;rewrite Nat.sub_diag in Y;injection Y as <-.
    assert (K:k=0) by (unfold k;lia);unfold src;rewrite K,Nat.add_0_r,(located_end _ _ _ Older).
    split;[exact Domain|];rewrite context_extent;fold ds m;rewrite firstn_app;fold m;rewrite Nat.sub_diag;unfold m;rewrite firstn_all,app_nil_r;lia.
Qed.
Lemma nested_extent cs e:nodes (proof_node (nest cs e))=length cs+domain_size cs+nodes (proof_node e).
Proof. induction cs;cbn [length domain_size proof_node nest nodes];lia. Qed.
Lemma new_domain xs ds:forall j c e p,nth_error ds j=Some c->placed xs p (proof_node (nest ds e))->
 let u:=p+j+domain_size (firstn j ds) in
 tag_at xs u=Some ePi /\ends xs u=p+nodes (proof_node (nest ds e)) /\placed xs (S u) (proof_node c).
Proof.
  induction ds as [|d ds IH];intros [|j] c e p J X u;try discriminate.
  - injection J as <-;replace u with p by (unfold u;cbn;lia);pose proof (located_head _ _ _ X) as H.
    split;[unfold tag_at;now rewrite H|];split;[apply located_end,X|exact (proj1 (children_placed _ _ _ X))].
  - pose proof (proj1 (proj2 (children_placed _ _ _ X))) as Y;set (q:=S p+nodes (proof_node d)) in *.
    destruct (IH j c e q J Y) as [T [D Z]];assert (E:u=q+j+domain_size (firstn j ds)) by (unfold u,q;cbn [firstn domain_size];lia).
    rewrite E;split;auto;split;auto;rewrite D;unfold q;cbn [nodes proof_node nest];lia.
Qed.
Lemma new_body xs cs e:forall p,placed xs p (proof_node (nest cs e))->placed xs (p+length cs+domain_size cs) (proof_node e).
Proof. induction cs;intros p X;[now rewrite !Nat.add_0_r|];pose proof (proj1 (proj2 (children_placed _ _ _ X))) as Y;
  specialize (IHcs _ Y);cbn [length domain_size];replace (p+S (length cs)+(nodes (proof_node a)+domain_size cs))
    with (S p+nodes (proof_node a)+length cs+domain_size cs) by lia;exact IHcs. Qed.
Lemma first_domain cs :forall j c,nth_error cs j=Some c->
 domain_size (firstn (S j) cs)=domain_size (firstn j cs)+nodes (proof_node c).
Proof. induction cs;intros [|j] c J;try discriminate;cbn [nth_error] in J;cbn [firstn domain_size];
  [injection J as <-;lia|change (nodes (proof_node a)+domain_size (firstn (S j) cs)=nodes (proof_node a)+domain_size (firstn j cs)+nodes (proof_node c));rewrite (IHcs j c J);lia]. Qed.
Lemma marker_next cs j c :nth_error cs j=Some c->marker cs (S j)=marker cs j+S (nodes (proof_node c)).
Proof. intro J;unfold marker;rewrite (first_domain _ _ _ J);lia. Qed.
Lemma marker_increasing cs :forall j k,j<=k->k<=length cs->marker cs j<=marker cs k.
Proof. intros j k J;induction J;intros K;[lia|];destruct (nth_error cs m) as [c|] eqn:C;[|apply nth_error_None in C;lia];
  rewrite (marker_next _ _ _ C);specialize (IHJ ltac:(lia));lia. Qed.
Lemma straddles cs i:2<=i<marker cs (length cs)->exists j c,nth_error cs j=Some c /\marker cs j<=i<marker cs (S j).
Proof.
  assert (Ind:forall k,k<=length cs->2<=i<marker cs k->exists j c,nth_error cs j=Some c /\marker cs j<=i<marker cs (S j)).
  { induction k;intros K I;[change (2<=i<2) in I;lia|].
    destruct (Nat.lt_ge_cases i (marker cs k)) as [B|B];[apply IHk;lia|].
    destruct (nth_error cs k) as [c|] eqn:C;[exists k,c;split;[exact C|lia]|apply nth_error_None in C;lia]. }
  apply Ind;lia.
Qed.
