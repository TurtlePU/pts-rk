From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMFrameLanes RAMParents RAMScopeFields RAMAncestors RAMDeclarations RAMBinding RAMScopeLanes
  RecordCodec RecordRequests FileBindings RawIntervals OperandArena RAMEraseStorage FrameDriver
  PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMMatrix PRAMWords RequestSlots.

(** The classifier of the subject is obtained by reads at its record and
    children. Physical term intervals have even codes and rank literals odd codes. *)
Inductive axis:=kind|left|right.
Definition triple {A} a (k l r:A):=match a with kind=>k|left=>l|right=>r end.
Definition ptr xs:=pointer xs (RAMEraseStorage.position xs).
Definition view_word xs a v:=let code:=encode (ptr xs) in match v with
 |missing=>0|RecordRequests.literal (single x)=>triple a 1 (code x) 0
 |RecordRequests.literal (virtual_product x y)=>triple a 2 (code x) (code y)
 |weakened k x=>triple a 3 (code x) k|applied b x=>triple a 4 (code b) (code x)
 |component_rank p=>triple a 5 p 0 end.
Definition twice x:=mul (lit 2) x.
Definition raw n p:=twice (choose (eq (half (half (half (load 1 p)))) (lit 1)) p (lit n)).
Definition erased n sentinel p:=twice (add (lit (S n)) (choose (lt p (lit n)) (load 75 p) sentinel)).
Record ports xs h (s:store) (endpos:form):Prop:={
 decoding:RequestSlots.inputs xs h s;
 depths:forall p,p<length xs->s 41 p=levels RAMAncestors.binding xs p;
 binders:forall p,p<length xs->s 45 p=binder xs p (payloads xs p);
 offsets:forall p,p<length xs->s 75 p=RAMEraseStorage.position xs p;
 outside_offset:forall i p,length xs<=p->value s i endpos=RAMEraseStorage.position xs p }.
Lemma raw_code xs h s i p:RequestSlots.inputs xs h s->value s i (raw (length xs) p)=encode (ptr xs) (raw_at (value s i p)).
Proof. intros [T _];unfold raw,twice;cbn [mul lit value calculate];rewrite choose_value;
 cbn [eq value calculate lit];rewrite T,(proj1 (meta xs (value s i p)));unfold ptr,pointer,raw_address,encode;
 destruct (tag_at xs (value s i p)) as [t|];[destruct t|];reflexivity. Qed.
Lemma erased_code xs h s sentinel i p:ports xs h s sentinel->
 value s i (erased (length xs) sentinel p)=encode (ptr xs) (erased_at (value s i p)).
Proof. intro M;unfold erased,twice;cbn [mul add lit value calculate];rewrite choose_value;cbn [lt lit value calculate];
 destruct (Nat.ltb_spec (value s i p) (length xs));cbn [Nat.b2n Nat.eqb];
 [rewrite (offsets _ _ _ _ M) by assumption|rewrite (outside_offset _ _ _ _ M i (value s i p)) by assumption];reflexivity. Qed.
Definition source_axis n sentinel a p:=let f:=RequestSlots.child p in let u:=ordinal p in let raw:=raw n in
 let erase:=erased n sentinel in let z:=lit 0 in let t k:=triple a (lit k) in
 choose (sameTag p (eVar 0))
  (choose (lt (load 3 p) (load 41 p)) (t 3 (erase (add (load 45 p) (lit 1))) (add (load 3 p) (lit 1))) z)
 (choose (sameTag p (eGlobal 0)) (t 3 (raw u) (load 41 p))
 (choose (sameTag p (eSort 0)) (t 1 (lit 1) z)
 (choose (sameTag p ePi) (t 5 p z)
 (choose (sameTag p eLam) (t 2 (erase (f 0)) (raw (f 1)))
 (choose (sameTag p eApp) (t 4 (raw (f 1)) (erase (f 3)))
 (choose (sameTag p eCast) (t 1 (erase (f 1)) z)
 (choose (sameTag p (eUse 0)) (choose (sameTag u rPi) (t 4 (raw (RequestSlots.child u 1)) (erase (f 0))) z) z))))))).
Lemma triple_value a s i x y z:value s i (triple a x y z)=triple a (value s i x) (value s i y) (value s i z).
Proof. destruct a;reflexivity. Qed.
Lemma within xs p t:tag_at xs p=Some t->p<length xs.
Proof. unfold tag_at;destruct (nth_error xs p) eqn:E;[intro;apply nth_error_Some;congruence|discriminate]. Qed.
Theorem source_value xs h s sentinel a i p:ports xs h s sentinel->
 value s i (source_axis (length xs) sentinel a p)=view_word xs a (RecordRequests.source xs (file_indices xs h) (value s i p)).
Proof.
 intro M;pose proof (decoding _ _ _ _ M) as B;destruct B as [T [E [G Count]]];pose proof (decoding _ _ _ _ M) as B.
 unfold source_axis;rewrite !choose_value,!(tag_value _ _ _ _ _ _ B),!triple_value,
 !(raw_code _ _ _ _ _ B),!(erased_code _ _ _ _ _ _ M),!(child_value _ _ _ _ _ _ B),!(ordinal_value _ _ _ _ _ B).
 set (j:=value s i p);cbn [lt add lit value calculate];fold j;rewrite G.
 destruct (meta xs j) as [Tag Arg];unfold RecordRequests.source;rewrite Tag,Arg.
 destruct (tag_at xs j) as [t|] eqn:K;[destruct t|];cbn [argument opcode Nat.b2n Nat.eqb view_word];try reflexivity.
 all: try rewrite (depths _ _ _ _ M j (within _ _ _ K));try rewrite (binders _ _ _ _ M j (within _ _ _ K));
 try rewrite Nat.add_1_r;try rewrite Arg,K;cbn [argument];try reflexivity.
 - destruct (index <? levels binding xs j);rewrite ?Nat.add_1_r;reflexivity.
 - unfold is_pi;change (opcode rPi) with 11;destruct (tags xs (statement_pos (file_indices xs h) name)=?11);reflexivity.
Qed.
