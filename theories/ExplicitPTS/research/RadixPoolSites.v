From Stdlib Require Import Arith.PeanoNat Arith.Wf_nat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing CompactRecords CompactMachine ClosedTarget RAMInput RecordCodec RecordRequests RAMPlacement RAMFileLayout.
From PTSrk.ExplicitPTS.research Require Import RadixOperandForest.
From PTSrk.ExplicitPTS.research Require RadixArgumentLayout RadixOperandOwner RadixOperandTokenSafe.
Import ListNotations.
Set Implicit Arguments.
Module L:=RadixArgumentLayout.
Definition site:=(bool*nat)%type.
Definition indexed:=(role*(nat*ast))%type.
Definition kids_at i x:=let n:=RadixOperandTokenSafe.nodes in match x with N0 _ _=>[]|N1 _ _ a=>[(S i,a)]|N2 _ _ a b=>[(S i,a);(S i+n a,b)]
 |N3 _ _ a b c=>[(S i,a);(S i+n a,b);(S i+n a+n b,c)]|N4 _ _ a b c d=>[(S i,a);(S i+n a,b);(S i+n a+n b,c);(S i+n a+n b+n c,d)]end.
Definition todo m i x:list indexed:=let ks:=kids_at i x in direction m(combine (map (child m(tag x))(seq 0(length ks)))ks).
Definition atop m i (acc:list site):=match m with Take b=>(b,i)::acc|_=>acc end.
Fixpoint select m i x(acc:list site):=let k:=child m(tag x)in let n:=RadixOperandTokenSafe.nodes in let z:=atop m i acc in match x with
 |N0 _ _=>z|N1 _ _ a=>select(k 0)(S i)a z|N2 _ _ a b=>
 if ahead m then select(k 1)(S i+n a)b(select(k 0)(S i)a z)else select(k 0)(S i)a(select(k 1)(S i+n a)b z)
 |N3 _ _ a b c=>if ahead m then select(k 2)(S i+n a+n b)c(select(k 1)(S i+n a)b(select(k 0)(S i)a z))
 else select(k 0)(S i)a(select(k 1)(S i+n a)b(select(k 2)(S i+n a+n b)c z))
 |N4 _ _ a b c d=>if ahead m then select(k 3)(S i+n a+n b+n c)d(select(k 2)(S i+n a+n b)c(select(k 1)(S i+n a)b(select(k 0)(S i)a z)))
 else select(k 0)(S i)a(select(k 1)(S i+n a)b(select(k 2)(S i+n a+n b)c(select(k 3)(S i+n a+n b+n c)d z)))end.
Fixpoint schedule(qs:list indexed)a:=match qs with []=>a|(m,(i,x))::qs=>schedule qs(select m i x a)end.
Lemma children m i x a:schedule(todo m i x)(atop m i a)=select m i x a.
Proof. destruct x,m;reflexivity. Qed.
Lemma omit x:forall i out,select Drop i x out=out.
Proof. induction x;intros;cbn [select child ahead atop];rewrite ?IHx,?IHx1,?IHx2,?IHx3,?IHx4;reflexivity. Qed.
Lemma keep b x:forall i a,select(Take b)i x a=(b,i)::a.
Proof. destruct x;intros;cbn [select child ahead atop];rewrite ?omit;reflexivity. Qed.
Definition rawkids i(x:RAMInput.node):=let n:=CompactRecords.nodes in match x with RAMInput.leaf _=>[]|RAMInput.unary _ a=>[(S i,a)]|RAMInput.binary _ a b=>[(S i,a);(S i+n a,b)]|
 RAMInput.ternary _ a b c=>[(S i,a);(S i+n a,b);(S i+n a+n b,c)]|RAMInput.quaternary _ a b c d=>[(S i,a);(S i+n a,b);(S i+n a+n b,c);(S i+n a+n b+n c,d)]end.
Fixpoint logical_sites m i(x:RAMInput.node)(acc:list site):=let k:=child m(tag_node x)in let n:=CompactRecords.nodes in let z:=atop m i acc in match x with
 |RAMInput.leaf _=>z|RAMInput.unary _ a=>logical_sites(k 0)(S i)a z
 |RAMInput.binary _ a b=>if ahead m then logical_sites(k 1)(S i+n a)b(logical_sites(k 0)(S i)a z)else logical_sites(k 0)(S i)a(logical_sites(k 1)(S i+n a)b z)
 |RAMInput.ternary _ a b c=>if ahead m then logical_sites(k 2)(S i+n a+n b)c(logical_sites(k 1)(S i+n a)b(logical_sites(k 0)(S i)a z))
 else logical_sites(k 0)(S i)a(logical_sites(k 1)(S i+n a)b(logical_sites(k 2)(S i+n a+n b)c z))
 |RAMInput.quaternary _ a b c d=>if ahead m then logical_sites(k 3)(S i+n a+n b+n c)d(logical_sites(k 2)(S i+n a+n b)c(logical_sites(k 1)(S i+n a)b(logical_sites(k 0)(S i)a z)))
 else logical_sites(k 0)(S i)a(logical_sites(k 1)(S i+n a)b(logical_sites(k 2)(S i+n a+n b)c(logical_sites(k 3)(S i+n a+n b+n c)d z)))end.
Lemma logical_select x:forall m i a,select m i x a=logical_sites m i(logical x)a.
Proof. induction x;intros m i a;destruct m;cbn [select logical logical_sites tag tag_node ahead atop];
 repeat rewrite roles_equal;repeat first[rewrite IHx|rewrite IHx1|rewrite IHx2|rewrite IHx3|rewrite IHx4];reflexivity. Qed.
Lemma ignored x:forall i a,logical_sites Drop i x a=a.
Proof. induction x;intros;cbn [logical_sites child ahead atop];rewrite ?IHx,?IHx1,?IHx2,?IHx3,?IHx4;reflexivity. Qed.
Lemma retained x:forall b i a,logical_sites(Take b)i x a=(b,i)::a.
Proof. destruct x;intros;cbn [logical_sites child ahead atop];rewrite ?ignored;reflexivity. Qed.
Fixpoint inline_at c p:list site:=let l:=L.proof_left p c in let r:=L.proof_right p c in match c with
 |occurrence _|sort_code _=>[]|use_code _ body=>inline_at body(S p)
 |application_code a _ x y=>(true,S p+L.raw_size a)::inline_at x l++inline_at y r
 |product_code x y|lambda_code x _ y|cast_code x y _ _=>inline_at x l++inline_at y r end.
Definition declared_at t p:list site:=match t with ClosedTarget.node prod_tag a b=>[(false,S p);(true,S p+L.raw_size a)]|_=>[]end.
Fixpoint file_at f p:=match f with empty_lib=>[]|next_entry prev code ty=>let atc:=S p+L.lib_size prev in
 declared_at ty(atc+L.proof_size code)++inline_at code atc++file_at prev(S p)end.
Lemma inline_address c:forall p a,logical_sites ProofTerm p(CompactRecords.proof_node c)a=inline_at c p++a.
Proof. induction c;intros;try destruct name;cbn [CompactRecords.proof_node logical_sites inline_at tag_node child ahead atop L.proof_left L.proof_right];
 rewrite ?IHc,?IHc1,?IHc2,?retained,?ignored;unfold L.raw_size,L.proof_size;cbn [List.app];now rewrite ?app_assoc.
Qed.
Lemma decl_address t:forall p a,logical_sites Statement p(CompactRecords.raw_node t)a=declared_at t p++a.
Proof. destruct t;try destruct o;intros;cbn [CompactRecords.raw_node logical_sites declared_at tag_node child ahead atop];rewrite ?retained,?ignored;reflexivity. Qed.
Theorem selected lib:forall p a,logical_sites File p(CompactRecords.library_node lib)a=file_at lib p++a.
Proof. induction lib;intros;cbn [CompactRecords.library_node logical_sites file_at tag_node child ahead atop];rewrite ?decl_address,?inline_address,?IHlib;unfold L.lib_size,L.proof_size;now rewrite ?app_assoc. Qed.
Lemma inline_count c:forall p,length(inline_at c p)=length(RadixOperands.inline_operands c).
Proof. induction c;intros;cbn[inline_at RadixOperands.inline_operands length];rewrite ?length_app,?IHc,?IHc1,?IHc2;reflexivity. Qed.
Lemma declared_count t p:length(declared_at t p)=length(RadixOperands.declared_operands t).
Proof. destruct t;try destruct o;reflexivity. Qed.
Lemma file_count f:forall p,length(file_at f p)=length(RadixOperands.file_operands f).
Proof. induction f;intros;cbn[file_at RadixOperands.file_operands];rewrite ?length_app,?declared_count,?inline_count,?IHf;reflexivity. Qed.
Print Assumptions selected.
