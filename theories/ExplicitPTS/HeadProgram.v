From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMFrameLanes RAMParents RAMAncestors RAMDeclarations RAMScopeLanes
  RecordCodec RecordRequests FileBindings PhysicalHeads FrameDriver
  PRAMScan PRAMProgram PRAMState MachineRun.
Import ListNotations.

(** Six contiguous columns feed the head computation. Invalid source
    addresses read zero. The first-token column points back to its own
    address when a query lies outside the input. *)
Inductive col:=op|arg|stop|depth|binder_at|first.
Definition index c:=match c with op=>0|arg=>1|stop=>2|depth=>3|binder_at=>4|first=>5 end.
Definition value xs c p:=match c with
 |op=>tags xs p|arg=>args xs p|stop=>ends xs p|depth=>levels RAMAncestors.binding xs p
 |binder_at=>binder xs p (payloads xs p)|first=>first_token xs p end.
Definition safe n c p v:=if p <? n then v else match c with first=>p|_=>0 end.
Definition input xs c p:=safe (length xs) c p (value xs c p).
Definition holds xs (m:memory):=forall c p,p<length xs->m LeftBank (index c*length xs+p)=value xs c p.
Inductive term:=Immediate (k:nat)|Here|Count|Get (c:col) (p:term)|Succ (a:term)|
 Sub (a b:term)|IfLess (a b t f:term)|IfEq (a b t f:term).
Fixpoint semantic xs count i t:=let f:=semantic xs count i in match t with Immediate k=>k|Here=>i|Count=>count
 |Get c v=>input xs c (f v)|Succ a=>S (f a)|Sub a b=>f a-f b
 |IfLess a b t e=>if f a <? f b then f t else f e|IfEq a b t e=>if f a =? f b then f t else f e end.
Fixpoint compile n t:=let f:=compile n in match t with Immediate k=>Const k|Here=>Lane|Count=>ReadAt RightBank (Const 0)
 |Get c v=>Select (ltE (f v) (Const n)) (ReadAt LeftBank (plusE (Const (index c*n)) (f v)))
   (match c with first=>f v|_=>Const 0 end)
 |Succ v=>plusE (f v) (Const 1)|Sub a b=>minusE (f a) (f b)
 |IfLess a b t e=>Select (ltE (f a) (f b)) (f t) (f e)
 |IfEq a b t e=>Select (eqE (f a) (f b)) (f t) (f e) end.
Lemma compiled xs count m i r t :holds xs m->m RightBank 0=count->eval m i r (compile (length xs) t)=semantic xs count i t.
Proof.
  intros W C;induction t;cbn [semantic compile eval plusE ltE eqE minusE calculate];
    rewrite ?IHt,?IHt1,?IHt2,?IHt3,?IHt4;auto;try lia.
  - unfold input,safe;destruct (Nat.ltb_spec0 (semantic xs count i t) (length xs)) as [I|I];cbn [Nat.eqb Nat.b2n].
    + apply W,I.
    + destruct c;auto.
  - destruct (_<?_);reflexivity.
  - destruct (semantic xs count i t1=?semantic xs count i t2);reflexivity.
Qed.
Definition isTag p t:=IfEq (Get op p) (Immediate (opcode t)).
Definition rankAt p t:=isTag p t (Succ (Get arg p)) (Immediate 0).
Definition erasedAt p:=rankAt (Get first p) (eSort 0).
Definition piAt p (yes:term):=isTag p rPi yes (Immediate 0).
Definition betaAt b a:=isTag b (rSort 0) (Succ (Get arg b))
  (isTag b (rVar 0) (IfEq (Get arg b) (Immediate 0) (erasedAt a) (Immediate 0)) (Immediate 0)).
Definition start p:=Succ p.
Definition child0 p:=start p.
Definition child1 p:=Get stop (child0 p).
Definition child2 p:=Get stop (child1 p).
Definition child3 p:=Get stop (child2 p).
Definition head:=let p:=Here in let k:=Get arg p in let zero:=Immediate 0 in
  let st:=Get stop (Get stop (Succ (Sub Count (Succ k)))) in
  isTag p (eSort 0) (Immediate 1)
  (isTag p (eVar 0) (IfLess k (Get depth p) (erasedAt (Succ (Get binder_at p))) zero)
  (isTag p (eGlobal 0) (rankAt st (rSort 0))
  (isTag p eApp (betaAt (child1 p) (child3 p))
  (isTag p eCast (erasedAt (child1 p))
  (isTag p (eUse 0) (piAt st (betaAt (child1 st) (child0 p))) zero))))).
Lemma memory_tag xs p : input xs op p=match tag_at xs p with Some t=>opcode t|None=>0 end.
Proof. unfold input,safe,value,tags,tag_at;destruct (Nat.ltb_spec0 p (length xs));[destruct (nth_error xs p) as [[[t|] e]|];reflexivity|now rewrite (proj2 (nth_error_None xs p) ltac:(lia))]. Qed.
Lemma memory_arg xs p : input xs arg p=match tag_at xs p with Some t=>argument t|None=>0 end.
Proof. unfold input,safe,value,args,tag_at;destruct (Nat.ltb_spec0 p (length xs));[destruct (nth_error xs p) as [[[t|] e]|];reflexivity|now rewrite (proj2 (nth_error_None xs p) ltac:(lia))]. Qed.
Lemma memory_end xs p :input xs stop p=ends xs p.
Proof. unfold input,safe,value;destruct (Nat.ltb_spec0 p (length xs));auto;unfold ends;now rewrite (proj2 (nth_error_None xs p) ltac:(lia)). Qed.
Lemma memory_first xs p :input xs first p=first_token xs p.
Proof.
  unfold input,safe,value;destruct (Nat.ltb_spec0 p (length xs));auto;unfold first_token;
    assert (K:skip_cast xs p=p) by (unfold skip_cast,tags;rewrite (proj2 (nth_error_None xs p) ltac:(lia));reflexivity).
  induction (scan_depth (length xs));cbn [jump];congruence.
Qed.
Definition encode (x:option nat):=match x with None=>0|Some v=>S v end.
Lemma rank_raw xs n i a:semantic xs n i (rankAt a (rSort 0))=encode (rank_of (raw_head xs (semantic xs n i a))).
Proof. unfold rankAt,isTag,raw_head;cbn [semantic];rewrite memory_tag,memory_arg;destruct (tag_at _ _) as [t|];try destruct t;try destruct index0;reflexivity. Qed.
Lemma rank_erased xs n i a:semantic xs n i (erasedAt a)=encode (rank_of (erased_head xs (semantic xs n i a))).
Proof. unfold erasedAt,rankAt,isTag,erased_head,direct_head;cbn [semantic];rewrite memory_first,memory_tag,memory_arg;destruct (tag_at _ _) as [t|];try destruct t;try destruct index0;reflexivity. Qed.
Lemma beta_result xs n i b a:semantic xs n i (betaAt b a)=match raw_head xs (semantic xs n i b) with
  |universe r=>S r|zero_index=>encode (rank_of (erased_head xs (semantic xs n i a)))|other=>0 end.
Proof. unfold betaAt,isTag,raw_head;cbn [semantic];rewrite memory_tag,memory_arg,rank_erased;
  destruct (tag_at _ _) as [t|];try destruct t;try destruct index0;reflexivity. Qed.
Lemma at_statement xs k i :semantic xs k i (Get stop (Get stop (Succ (Sub Count (Succ (Get arg Here))))))=
  statement_address xs 0 k (input xs arg i).
Proof. cbn [semantic];rewrite !memory_end;reflexivity. Qed.
Lemma is_tag_test xs n i a t yes no :semantic xs n i (isTag a t yes no)=
  if tags xs (semantic xs n i a)=?opcode t then semantic xs n i yes else semantic xs n i no.
Proof. unfold isTag;cbn [semantic];rewrite memory_tag;unfold tags,tag_at;destruct (nth_error xs _) as [[[x|] e]|];reflexivity. Qed.
Lemma pi_test xs n i a yes :semantic xs n i (piAt a yes)=
  if is_pi xs (semantic xs n i a) then semantic xs n i yes else 0.
Proof. apply is_tag_test. Qed.
Lemma subfields xs n i a :
  semantic xs n i (child0 a)=child xs (semantic xs n i a) 0 /\
  semantic xs n i (child1 a)=child xs (semantic xs n i a) 1 /\
  semantic xs n i (child3 a)=child xs (semantic xs n i a) 3.
Proof. unfold child3,child2,child1,child0,start,child;cbn [semantic Nat.iter];now rewrite !memory_end. Qed.
Theorem head_value xs k p :semantic xs k p head=encode (rank_before xs (file_indices xs k) p).
Proof.
  unfold head;rewrite !is_tag_test,pi_test,!beta_result,!rank_erased,!rank_raw;rewrite !at_statement.
  pose proof (subfields xs k p Here) as [A [B C]];rewrite ?A,?B,?C;change (semantic xs k p Here) with p in *.
  set (s:=Get stop (Get stop (Succ (Sub Count (Succ (Get arg Here)))))).
  rewrite (proj1 (proj2 (subfields xs k p s))),at_statement.
  assert (Op:tags xs p=match tag_at xs p with Some t=>opcode t|None=>0 end)
    by (unfold tags,tag_at;destruct (nth_error xs p) as [[[t|] e]|];reflexivity).
  unfold rank_before;rewrite !Op;cbn [statement_pos file_indices semantic];rewrite !memory_arg;
    destruct (tag_at xs p) as [t|] eqn:Q;[|reflexivity].
  assert (P:p<length xs) by (unfold tag_at in Q;destruct (nth_error xs p) eqn:V;[apply nth_error_Some;congruence|discriminate]).
  assert (Payload:payloads xs p=payload t)
    by (unfold tag_at in Q;unfold payloads;destruct (nth_error xs p) as [[[u|] v]|];inversion Q;reflexivity).
  destruct t;cbn [opcode Nat.eqb argument];try reflexivity.
  all: rewrite ?rank_erased;cbn [semantic];try rewrite memory_arg,Q;unfold input,safe,value;
    rewrite ?(proj2 (Nat.ltb_lt p (length xs)) P),?Payload;cbn [payload argument];try reflexivity.
  all: repeat match goal with |-context[if ?b then _ else _]=>destruct b end;try reflexivity.
  all: repeat match goal with |-context[match ?h with universe _=>_ | zero_index=>_ | other=>_ end]=>destruct h end;reflexivity.
Qed.
Definition command n packed count_bank result:=Command n packed count_bank result (Publish Lane (compile n head)).
Theorem prepared_heads xs k packed count_bank result m :
  let c:=command (length xs) packed count_bank result in holds xs (incoming m c) ->m count_bank 0=k ->
  legal_stage (as_stage c m) /\forall p,p<length xs->transition c m result p=encode (rank_before xs (file_indices xs k) p).
Proof. intros c H C;destruct (command_lane c m ltac:(intros;reflexivity)) as [L A];split;auto;intros p P.
  change (transition c m (destination c) p=encode (rank_before xs (file_indices xs k) p));rewrite (A _ P);cbn [c command lane_program execute snd].
  rewrite compiled with (count:=k) by assumption;apply head_value.
Qed.
