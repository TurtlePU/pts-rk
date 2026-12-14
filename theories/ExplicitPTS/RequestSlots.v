From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMFrameLanes RAMDeclarations RAMScopeFields RecordCodec FrameDriver
 CompactViews ParallelJudgments RecordRequests FileBindings PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMMatrix.
Import ListNotations.

(** The first pass emits an operation and its physical record addresses.
    The second pass resolves the subject's classifier and operand ranges.
    Every tree or compact record owns four adjacent ordinary request rows. *)
Inductive slot A:=idle|invalid|sort (p:A)|inline (p:A) (product:bool) (x y:A)
 |shared (p x:A)|same (p x:A)|paths (p q:A).
Arguments idle {A}. Arguments invalid {A}. Arguments sort {A}.
Arguments inline {A}. Arguments shared {A}. Arguments same {A}. Arguments paths {A}.
Inductive axis:=action|subject|pair|first|second.
Definition field {A} (num:nat->A) a (r:slot A):=let z:=num 0 in match a,r with
 |action,idle=>z|action,invalid=>num 1|action,sort _=>num 2|action,inline _ _ _ _=>num 3
 |action,shared _ _=>num 4|action,same _ _=>num 5|action,paths _ _=>num 6
 |subject,sort p|subject,inline p _ _ _|subject,shared p _|subject,same p _|subject,paths p _=>p
 |pair,inline _ true _ _=>num 1
 |first,inline _ _ x _|first,shared _ x|first,same _ x|first,paths _ x=>x
 |second,inline _ _ _ y=>y|_,_=>z end.
Definition address (x:base):=match x with raw_at p|erased_at p|known_rank p=>p end.
Definition describe r:slot nat:=match r with None=>idle|Some impossible=>invalid|Some (sort_test p)=>sort p
 |Some (type_test p inline_field (single x))=>inline p false (address x) 0
 |Some (type_test p inline_field (virtual_product x y))=>inline p true (address x) (address y)
 |Some (type_test p (statement_field _) (single x))=>shared p (address x)
 |Some (equality a b)=>same (address a) (address b)|Some (path_test p q)=>paths p q|_=>invalid end.
Definition ordinal (e:form):=let ix:=load 3 e in let ord:=sub (load 46 (lit 0)) (add ix (lit 1)) in
 load 2 (load 2 (add ord (lit 1))).
Fixpoint child (p:form) k:=match k with 0=>add p (lit 1)|S j=>load 2 (child p j) end.
Definition inputs xs k (s:store):=(forall i,s 1 i=tags xs i) /\(forall i,s 2 i=ends xs i) /\(forall i,s 3 i=args xs i) /\s 46 0=k.
Lemma child_value xs k s p j i:inputs xs k s->value s i (child p j)=RecordRequests.child xs (value s i p) j.
Proof. intros [_ [E _]];induction j;[cbn [child add lit value calculate];apply Nat.add_1_r|
 cbn [child value];rewrite IHj,E;reflexivity]. Qed.
Lemma ordinal_value xs k s p i:inputs xs k s->value s i (ordinal p)=statement_pos (file_indices xs k) (args xs (value s i p)).
Proof. intros [_ [E [A K]]];unfold ordinal;cbn [value add sub lit calculate];rewrite !E,A,K,!Nat.add_1_r;reflexivity. Qed.
Definition sameTag s t:=eq (load 1 s) (lit (opcode t)).
Definition four k a b c d:=choose (eq k (lit 0)) a (choose (eq k (lit 1)) b (choose (eq k (lit 2)) c d)).
Lemma four_value m i k a b c d:value m i (four k a b c d)=
 match value m i k with 0=>value m i a|1=>value m i b|2=>value m i c|_=>value m i d end.
Proof. unfold four;rewrite !choice;cbn [eq lit value calculate];destruct (value m i k) as [|[|[|j]]];reflexivity. Qed.
Definition choose_slots a k r0 r1 r2 r3:=four k (field lit a r0) (field lit a r1) (field lit a r2) (field lit a r3).
Definition row_axis a p k:=let f:=child p in let u:=ordinal p in let select:=choose_slots a k in
 choose (sameTag p eLam) (select (sort (f 0)) (inline (f 2) false (f 1) (lit 0)) idle idle)
 (choose (sameTag p eApp) (select (inline (f 2) true (f 0) (f 1)) (inline (f 3) false (f 0) (lit 0)) idle idle)
 (choose (sameTag p eCast) (select (sort (f 1)) (inline (f 0) false (child (f 2) 0) (lit 0)) (same (f 1) (child (f 3) 0)) (paths (f 2) (f 3)))
 (choose (sameTag p (eUse 0)) (choose (sameTag u rPi) (select (shared (f 0) (child u 0)) idle idle idle) (select invalid idle idle idle))
 (choose (sameTag p Framing.entry) (select (inline (f 1) false (f 2) (lit 0)) idle idle idle) (field lit a idle))))).
Lemma tag_value xs k s i p t:inputs xs k s->value s i (sameTag p t)=Nat.b2n (tags xs (value s i p)=?opcode t).
Proof. intros [T _];unfold sameTag;cbn [eq lit value calculate];now rewrite T. Qed.
Lemma meta xs p:tags xs p=match tag_at xs p with Some t=>opcode t|None=>0 end /\
 args xs p=match tag_at xs p with Some t=>argument t|None=>0 end.
Proof. unfold tags,args,tag_at;destruct (nth_error xs p) as [[[t|] e]|];split;reflexivity. Qed.
Lemma row_axis_value xs h s a p k i:inputs xs h s->value s i k<4->
 value s i (row_axis a p k)=field (fun n=>n) a
  (describe (nth_error (at_node xs (file_indices xs h) (value s i p)) (value s i k))).
Proof.
 intros M Bound;unfold row_axis;rewrite !choice,!(tag_value _ _ _ _ _ _ M), (ordinal_value _ _ _ _ _ M).
 set (b:=value s i p);destruct (meta xs b) as [Tag Arg];unfold at_node;fold b;rewrite Tag,Arg.
 set (code:=tag_at xs b) in *;unfold choose_slots;rewrite !four_value.
 destruct code as [t|];try destruct t;cbn [opcode Nat.eqb Nat.b2n argument] in *;try destruct a;
 destruct (value s i k) as [|[|[|[|l]]]];try lia;
 cbn [nth_error field describe address lit value Nat.b2n Nat.eqb];rewrite ?(child_value _ _ _ _ _ _ M),?(ordinal_value _ _ _ _ _ M);fold b;
 try reflexivity.
 all: unfold is_pi;change (opcode rPi) with 11;destruct (tags xs (statement_pos (file_indices xs h) name)=?11);cbn [Nat.b2n Nat.eqb nth_error describe field address];try reflexivity.
 all: rewrite ?(child_value _ _ _ _ _ _ M),?(ordinal_value _ _ _ _ _ M);fold b;rewrite ?Arg;reflexivity.
Qed.
