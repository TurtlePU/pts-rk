From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMAncestors RAMParents
  RAMParallelFrame RAMFrameLanes CompactScope CompactRecords ClosedTarget CompactMachine MarkedCursor.
Import ListNotations.

Definition local_check g h t := match t with
  | rVar k|eVar k=>k <? h | rGlobal j|eGlobal j|eUse j=>j <? g | _=>true end.
Definition next_h h t i := h+increment binding t i.
Definition next_g g t i := g-increment previous_entry t i.
Fixpoint scoped g h x : bool :=
  let t:=top x in let check:=fun i=>scoped (next_g g t i) (next_h h t i) in
  local_check g h t && match x with RAMInput.leaf _ =>true | unary _ a=>check 0 a
  | binary _ a b=>check 0 a && check 1 b
  | ternary _ a b c=>check 0 a && check 1 b && check 2 c
  | quaternary _ a b c d=>check 0 a && check 1 b && check 2 c && check 3 d end.

Definition current_g capacity xs i:=capacity - S (levels previous_entry xs i).
Definition current_h xs i:=levels binding xs i.
Definition live xs g i := match nth_error xs i with Some (Cell (Some t) _)=>
  local_check (current_g g xs i) (current_h xs i) t | _=>false end.
Definition occupied xs g lo sz:=forall i,lo<=i<lo+sz -> live xs g i=true.
Lemma divide xs g p n m : occupied xs g p (n+m) <-> occupied xs g p n /\ occupied xs g (p+n) m.
Proof. unfold occupied;split;[intro A;split;intros;apply A;lia|intros [A B] i I;destruct (Nat.lt_ge_cases i (p+n));[apply A|apply B];lia]. Qed.
Lemma first xs g p n : occupied xs g p (S n) <-> live xs g p=true /\ occupied xs g (S p) n.
Proof. unfold occupied;split;[intro A;split;[apply A;lia|intros;apply A;lia]|intros [A B] i I;destruct (Nat.eq_dec p i) as [->|];auto;apply B;lia]. Qed.
Lemma vacant_span xs g p: occupied xs g p 0.
Proof. intros i I;lia. Qed.

Lemma field_levels xs p x cap : framed_region xs -> shape x -> placed xs p x ->
  forall i, i<length (children_of x) ->
  let j:=position p x i in current_g cap xs j=next_g (current_g cap xs p) (top x) i /\
  current_h xs j=next_h (current_h xs p) (top x) i.
Proof.
  intros F A X i I;cbn zeta;destruct (canonical_children _ _ _ F A X i I) as [P [H [G _]]].
  assert (J : 0<position p x i<length xs).
  { pose proof X as W; pose proof (located_size _ _ _ X) as B; pose proof (children_placed _ _ _ X) as C.
    destruct x;cbn [length children_of] in I;[lia|..].
    all: cbn [children_of situated] in C; repeat match type of C with _ /\ _=>destruct C as [? C] end;
      repeat match goal with Y:placed _ _ ?y |- _=>let V:=fresh in pose proof (nonempty_size y) as V;apply located_size in Y end;
      repeat (destruct i as [|i];[idtac|cbn in I;try lia]);
      unfold position;cbn [children_of starts nth nodes] in *;lia. }
  unfold current_g,current_h,next_g,next_h.
  rewrite (level_edge xs previous_entry _ J), (level_edge xs binding _ J),P,G,H;split;lia.
Qed.

Lemma scoped_physical xs cap (x:RAMInput.node) : forall p,
  framed_region xs -> shape x -> placed xs p x ->
  (scoped (current_g cap xs p) (current_h xs p) x=true <-> occupied xs cap p (nodes x)).
Proof.
  induction x;intros p F A X;
  pose proof (field_levels _ _ _ cap F A X) as E;
  pose proof (children_placed _ _ _ X) as C;
  pose proof (located_head _ _ _ X) as T;
  assert (R:live xs cap p=local_check (current_g cap xs p) (current_h xs p) (top
    ltac:(match type of X with placed _ _ ?x=>exact x end))) by (unfold live;now rewrite T);
  cbn [shape] in A; repeat match type of A with _ /\ _=>destruct A as [? A] end;
  cbn [children_of situated] in C;repeat match type of C with _ /\ _=>destruct C as [? C] end;
  cbn [nodes];rewrite first,R;cbn [scoped];cbn [top] in R |- *;
  repeat rewrite andb_true_iff; repeat rewrite divide.
  all: try solve [intuition auto using vacant_span].
  all: repeat match goal with
    | H: forall p,framed_region ?arr -> shape ?x -> placed ?arr p ?x -> _, A:shape ?x, X:placed ?arr ?p ?x |- _=>
      specialize (H p F A X)
    end.
  all: let rec fields j := first [
      let A:=fresh in assert (A:=E j ltac:(cbn [children_of length];lia));
      cbn zeta in A; unfold position in A; cbn [children_of starts nth top] in A;
      let G:=fresh in let H:=fresh in destruct A as [G H];
      rewrite <- G, <- H; fields (S j)
    | idtac] in fields 0.
  all: rewrite ?Nat.add_assoc; repeat match goal with IH : (_ <-> occupied _ _ _ _) |- _ => rewrite <- IH;clear IH end; tauto.
Qed.

Lemma scope_raw t : forall g h, scoped g h (raw_node t)=scoped_tree g h t.
Proof.
  induction t; intros;try destruct o;
    cbn [raw_node scoped scoped_tree scoped_name top local_check next_g next_h increment under Nat.b2n Nat.eqb Nat.ltb andb];
    unfold next_g,next_h; cbn [increment Nat.eqb Nat.ltb Nat.b2n]; rewrite ?Nat.add_0_r,?Nat.add_1_r,?Nat.sub_0_r,?IHt1,?IHt2;try reflexivity;now rewrite andb_true_r.
Qed.
Lemma scope_arrows ts : forall g h, scoped g h (arrows_node ts)=forallb (fun s=>scoped_tree g h (snd s)) ts.
Proof.
  induction ts as [|[p t] ts IH];intros;cbn [scoped arrows_node forallb top local_check next_h next_g increment Nat.b2n andb snd];
    unfold next_g,next_h; cbn [increment Nat.eqb Nat.ltb Nat.b2n]; rewrite ?Nat.add_0_r,?Nat.sub_0_r,?scope_raw,?IH;reflexivity.
Qed.
Lemma scope_trail p g h : scoped g h (trail_node p)=scoped_path g h p.
Proof.
  destruct p as [t ts]; cbn [scoped trail_node top fst snd local_check next_h next_g increment Nat.b2n andb];
    unfold next_g,next_h;cbn [increment Nat.eqb Nat.ltb Nat.b2n];unfold scoped_path; cbn [fst snd]; now rewrite Nat.add_0_r,Nat.sub_0_r,scope_raw,scope_arrows.
Qed.
Fixpoint lexical_code c:=match c with occurrence (rank _)|occurrence (ClosedTarget.node _ _ _)=>False
  | occurrence _|sort_code _=>True | use_code _ a=>lexical_code a
  | product_code a b|lambda_code a _ b|application_code _ _ a b|cast_code a b _ _ =>lexical_code a /\ lexical_code b end.
Fixpoint lexical_file f:=match f with empty_lib=>True | next_entry p c _=>lexical_file p /\ lexical_code c end.
Lemma scope_code c : lexical_code c -> forall g h, scoped g h (proof_node c)=scoped_code g h c.
Proof.
  induction c; cbn [lexical_code]; intros L g h;try match type of L with _ /\ _=>destruct L as [L1 L2] end;try destruct name;try contradiction;
    cbn [proof_node scoped_code scoped_name scoped top local_check next_g next_h increment Nat.eqb Nat.ltb Nat.b2n andb];
    unfold next_g,next_h; cbn [increment Nat.eqb Nat.ltb Nat.b2n];rewrite ?Nat.add_1_r,?Nat.add_0_r,?Nat.sub_0_r,?IHc1,?IHc2,?IHc,?scope_raw,?scope_trail by assumption;
    try reflexivity; now rewrite andb_true_r.
Qed.
Lemma scope_file f : lexical_file f -> scoped (entries f-1) 0 (library_node f)=scoped_file f.
Proof.
  induction f;[reflexivity|];intros [A C];specialize (IHf A).
  cbn [entries library_node scoped scoped_file top local_check next_h next_g increment Nat.eqb Nat.b2n andb].
  unfold next_g,next_h;cbn [increment Nat.eqb Nat.b2n Nat.sub Nat.add];rewrite !Nat.sub_0_r,IHf,scope_code by assumption;rewrite scope_raw;reflexivity.
Qed.

Definition lexical it:=match it with term_item c=>lexical_code c |library_item f=>lexical_file f | _=>True end.
Lemma push_lexical t s out : push_item t s=Some out -> Forall lexical s -> Forall lexical out.
Proof.
  destruct t;cbn [push_item];
    repeat match goal with
    | |- context[match ?s with nil=>_ | _::_=>_ end]=>destruct s;try discriminate
    | |- context[match ?i with ordinary _=>_ | _=>_ end]=>destruct i;try discriminate end;
    intros E L;inversion E;subst;repeat match goal with H:Forall _ (_::_) |- _=>inversion H;subst;clear H end;
    constructor;cbn [lexical lexical_code lexical_file] in *;auto.
Qed.
Lemma parsed_lexical xs f : parse xs=Some f -> lexical_file f.
Proof.
  unfold parse;remember (map Framing.code xs) as toks;clear xs Heqtoks.
  assert (W : forall s,fold_right item_step (Some []) toks=Some s -> Forall lexical s).
  { induction toks as [|[t|] ts IH];cbn;intros s E;[inversion E;constructor| |discriminate].
    destruct (fold_right item_step (Some []) ts) as [s'|];[|discriminate];eapply push_lexical;[exact E|now apply IH]. }
  destruct (fold_right item_step (Some []) toks) as [[|it [|u us]]|];try discriminate.
  destruct it;try discriminate;intros E;inversion E;subst;specialize (W _ eq_refl);now inversion W.
  destruct it;discriminate.
Qed.
Theorem file_scope_cells xs f : CompactRecords.represents xs f -> lexical_file f ->
  (scoped_file f=true <-> occupied xs (entries f) 0 (length xs)).
Proof.
  intros Z L; pose proof (proj1 (file_offsets xs f) Z) as E.
  assert (F : framed_region xs) by (apply (every_record Framing.library);apply framing_exact;apply Z).
  assert (X : placed xs 0 (library_node f)) by (exists [];exact E).
  pose proof (scoped_physical xs (entries f) _ 0 F (proj2 (file_form f)) X) as T.
  unfold current_g,current_h in T; rewrite !level_zero,scope_file in T by exact L.
  assert (S:nodes (library_node f)=length xs) by (rewrite E,emitted_size;cbn;lia).
  now rewrite S in T.
Qed.
