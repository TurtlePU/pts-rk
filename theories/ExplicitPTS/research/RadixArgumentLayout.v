From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget CompactMachine CompactScope CompactRecords RecordRequests Intervals.
From PTSrk.ExplicitPTS.research Require RadixOperandForest AdaptiveMarker.
Import ListNotations.
Set Implicit Arguments.
(** A wrapper identifies the original compact proof record. Casts attach a
    second wrapper to their left child and start a separate component for the
    type proof. Thus every erased subproof occupies one contiguous interval. *)
Inductive atom:Set:=Sort(n:nat)|Global(n:nat)|Index(n:nat).
Inductive expr:Set:=Leaf(a:atom)|Fork(op:ClosedTarget.op)(l r:expr)|Owner(site:nat)(x:expr).
Definition atom_tree a:=match a with Sort n=>rank n|Global n=>symbol(S n)|Index n=>index n end.
Fixpoint term e:=match e with Leaf a=>atom_tree a|Fork op l r=>ClosedTarget.node op(term l)(term r)|Owner _ x=>term x end.
Definition raw_size t:=CompactRecords.nodes(CompactRecords.raw_node t).
Definition proof_size c:=CompactRecords.nodes(CompactRecords.proof_node c).
Definition lib_size f:=CompactRecords.nodes(CompactRecords.library_node f).
Definition proof_left p c:=match c with application_code a b _ _=>S p+raw_size a+raw_size b|_=>S p end.
Definition proof_right p c:=match c with product_code a _|cast_code a _ _ _=>S p+proof_size a
 |lambda_code a b _=>S p+proof_size a+raw_size b|application_code a b l _=>S p+raw_size a+raw_size b+proof_size l|_=>S p end.
Definition head t:=match t with symbol n=>Global n|index n=>Index n|_=>Sort 0 end.
Fixpoint main c p:=Owner p(match c with occurrence t=>Leaf(head t)|sort_code n=>Leaf(Sort n)
 |product_code l r=>Fork prod_tag(main l(proof_left p c))(main r(proof_right p c))
 |lambda_code l _ r=>Fork lam_tag(main l(proof_left p c))(main r(proof_right p c))
 |application_code _ _ l r=>Fork app_tag(main l(proof_left p c))(main r(proof_right p c))
 |cast_code l _ _ _=>main l(proof_left p c)|use_code n r=>Fork app_tag(Leaf(Global n))(main r(S p))end).
Fixpoint side c p (acc:list expr):=match c with
 |product_code l r|lambda_code l _ r|application_code _ _ l r=>side r(proof_right p c)(side l(proof_left p c)acc)
 |cast_code l r _ _=>main r(proof_right p c)::side r(proof_right p c)(side l(proof_left p c)acc)
 |use_code _ r=>side r(S p)acc|_=>acc end.
Fixpoint roots f p(acc:list expr):=match f with empty_lib=>acc|next_entry prev c _=>
 let atc:=S p+lib_size prev in main c atc::side c atc(roots prev(S p)acc)end.
Fixpoint labels c p:(list(nat*code)):= (p,c)::match c with
 |product_code l r|lambda_code l _ r|application_code _ _ l r|cast_code l r _ _=>labels l(proof_left p c)++labels r(proof_right p c)
 |use_code _ r=>labels r(S p)|_=>[]end.
Fixpoint records f p:=match f with empty_lib=>[]|next_entry prev c _=>labels c(S p+lib_size prev)++records prev(S p)end.
Fixpoint locate e p:list(nat*nat):=match e with Leaf _=>[]|Fork _ l r=>locate l(S p)++locate r(S p+ClosedTarget.size(term l))
 |Owner src x=>(src,p)::locate x p end.
Fixpoint directory rs p:=match rs with []=>[]|x::xs=>locate x p++directory xs(p+ClosedTarget.size(term x))end.
Definition text rs:=flat_map(fun e=>prefix(term e))rs.
Fixpoint legal c:=match c with occurrence t=>match t with symbol _|index _=>True|_=>False end|sort_code _=>True
 |product_code l r|lambda_code l _ r|application_code _ _ l r|cast_code l r _ _=>legal l /\legal r|use_code _ r=>legal r end.
Fixpoint legal_file f:=match f with empty_lib=>True|next_entry prev c _=>legal c /\legal_file prev end.
Lemma scoped_legal c:forall g h,scoped_code g h c=true->legal c.
Proof. induction c;intros g h H;cbn [scoped_code]in H;cbn [legal];repeat rewrite andb_true_iff in H;repeat match goal with W:_ /\ _|-_=>destruct W end;
 try destruct name;try discriminate;intuition eauto. Qed.
Lemma file_legal f:scoped_file f=true->legal_file f.
Proof. induction f;cbn [scoped_file legal_file];intro H;auto;repeat rewrite andb_true_iff in H;intuition eauto using scoped_legal. Qed.
Lemma erased c:legal c->forall p,term(main c p)=AdaptiveMarker.embed(RecordRequests.erase c).
Proof. induction c;intros L p;cbn [legal]in L;try match type of L with _ /\ _=>destruct L as [L R]end;cbn [main term RecordRequests.erase AdaptiveMarker.embed];
 try destruct name;try contradiction;rewrite ?IHc,?IHc1,?IHc2 by assumption;reflexivity. Qed.
Inductive owns(src:nat)(u:expr):expr->Prop:=here x:u=Owner src x->owns src u u|in_owner p x:owns src u x->owns src u(Owner p x)|
 left op l r:owns src u l->owns src u(Fork op l r)|right op l r:owns src u r->owns src u(Fork op l r).
Definition present src u rs:=exists e,In e rs /\owns src u e.
Lemma suffix_side c:forall p a, incl a(side c p a).
Proof. induction c;intros p a e H;cbn [side];auto;try (eapply IHc2;eapply IHc1;exact H);try(eapply IHc;exact H);right;eapply IHc2;eapply IHc1;exact H. Qed.
Lemma suffix_roots f:forall p a,incl a(roots f p a).
Proof. induction f;intros p a;[apply incl_refl|];cbn [roots];intros e H;right;eapply suffix_side;eapply IHf;exact H. Qed.
Lemma side_app c:forall p a b,side c p(a++b)=side c p a++b.
Proof. induction c;intros p a0 b0;cbn [side];rewrite ?IHc,?IHc1,?IHc2;reflexivity. Qed.
Lemma side_kept c p a e:In e(side c p [])->In e(side c p a).
Proof. intro H;change a with([]++a)at 1;rewrite side_app;apply in_or_app;auto. Qed.
Lemma subproof c:forall i p t a,In(p,t)(labels c i)->present p(main t p)(main c i::side c i a).
Proof.
 induction c;intros i p t acc Found;cbn [labels]in Found;destruct Found as [Same|Below];try contradiction.
 all:try solve[injection Same as <- <-;eexists;split;[left;reflexivity|eapply here;reflexivity]].
 all:try(apply in_app_or in Below as [Below|Below]).
 all:match goal with B:In _ (labels ?l ?atc),IH:forall _ _ _ _,In _ (labels ?l _)->_ |- _ =>
   destruct(IH atc p t [] B)as [z [[Z|Z] O]]
 end.
 all:try subst z;cbn [side main].
 all:try solve[eexists;split;[left;reflexivity|apply in_owner;first[apply left;exact O|apply right;exact O|exact O]]].
 all:try solve[eexists;split;[right;left;reflexivity|exact O]].
 all:eexists;split;[right;try right;first[apply side_kept;exact Z|apply suffix_side;apply side_kept;exact Z]|exact O].
Qed.
Lemma in_file f:forall i p t a,In(p,t)(records f i)->present p(main t p)(roots f i a).
Proof. induction f as [|prev IH c ty];intros;[contradiction|];cbn [records]in H;apply in_app_or in H as [Here|Deep].
 - apply subproof,Here.
 - destruct(IH (S i)p t a Deep)as [z [At O]];exists z;split;[cbn [roots];right;apply suffix_side;exact At|exact O].
Qed.
Lemma indexed_code c:legal c->forall i p t,In(p,t)(labels c i)->legal t.
Proof. induction c;intros L i p t H;cbn [labels]in H;destruct H as [Same|Below];try(injection Same as <- <-;exact L);try contradiction;
 cbn [legal]in L;try destruct L as [L R];try(apply in_app_or in Below as [Below|Below]);eauto. Qed.
Lemma indexed_file f:legal_file f->forall i p t,In(p,t)(records f i)->legal t.
Proof. induction f;intros L i p t H;[contradiction|];cbn [legal_file]in L;destruct L;cbn [records]in H;apply in_app_or in H as [H|H];eauto using indexed_code. Qed.
Lemma interval e p u:owns p u e->forall i,exists pre post,
 prefix(term e)=pre++prefix(term u)++post /\In(p,i+length pre)(locate e i).
Proof. induction 1;intro i.
 - subst;exists [],[];cbn [length List.app locate];rewrite app_nil_r,Nat.add_0_r;split;[reflexivity|left;reflexivity].
 - destruct(IHowns i)as [a [b [E At]]];exists a,b;split;[exact E|right;exact At].
 - destruct(IHowns(S i))as [a [b [E At]]].
   exists(binary_token op::a),(b++prefix(term r));split.
   + cbn [term prefix List.app];rewrite E,!app_assoc;reflexivity.
   + cbn [locate length];apply in_or_app;left;replace(i+S(length a))with(S i+length a)by lia;exact At.
 - destruct(IHowns(S i+ClosedTarget.size(term l)))as [a [b [E At]]].
   exists(binary_token op::prefix(term l)++a),b;split.
   + cbn [term prefix List.app];rewrite E,!app_assoc;reflexivity.
   + cbn [locate length];rewrite length_app,prefix_length;apply in_or_app;right;
     replace(i+S(ClosedTarget.size(term l)+length a))with(S i+ClosedTarget.size(term l)+length a)by lia;exact At.
Qed.
Lemma shared_interval rs p u:present p u rs->forall i,exists a b,
 text rs=a++prefix(term u)++b /\In(p,i+length a)(directory rs i).
Proof. intros [e [At Owner0]];induction rs as[|x rs IH];[contradiction|];destruct At as [->|At];intro i.
 - destruct(interval Owner0 i)as [a [b [E D]]];exists a,(b++text rs);split;[unfold text;cbn [flat_map];rewrite E,!app_assoc;reflexivity|
   cbn [directory];apply in_or_app;auto].
 - destruct(IH At(i+ClosedTarget.size(term x)))as [a [b [E D]]];exists(prefix(term x)++a),b;split.
   + change(prefix(term x)++text rs=(prefix(term x)++a)++prefix(term u)++b);rewrite E,!app_assoc;reflexivity.
   + cbn [directory];apply in_or_app;right;rewrite length_app,prefix_length;rewrite Nat.add_assoc;exact D.
Qed.
Theorem argument_interval f p c:scoped_file f=true->In(p,c)(records f 0)->exists before after,
 text(roots f 0 [])=before++prefix(AdaptiveMarker.embed(RecordRequests.erase c))++after /\
 In(p,length before)(directory(roots f 0 [])0).
Proof. intros Sc H;pose proof(file_legal f Sc)as L;destruct(shared_interval(@in_file f 0 p c [] H)0)as[a [b [E D]]];exists a,b;
 rewrite(@erased c(@indexed_file f L 0 p c H) p)in E;auto. Qed.
Definition tokens e:=ClosedTarget.size(term e).
Definition total rs:=fold_right(fun e n=>tokens e+n)0 rs.
Lemma code_budget c:forall p a,tokens(main c p)+total(side c p a)<=2*proof_size c+total a.
Proof.
 induction c;intros p a0;cbn [main side tokens term ClosedTarget.size];try(destruct name;reflexivity);try destruct name;
 cbn [main side tokens term ClosedTarget.size head atom_tree];unfold proof_size in *;cbn [CompactRecords.proof_node CompactRecords.nodes]in *;try lia.
 all:repeat match goal with IH:forall p a,tokens(main ?c p)+total(side ?c p a)<=_ |-context[side ?c ?j ?a]=>specialize(IH j a)end.
 all:unfold total,tokens in *;cbn [fold_right]in *;lia.
Qed.
Lemma file_budget f:forall p a,total(roots f p a)<=2*lib_size f+total a.
Proof. induction f;intros p a;[cbn [roots];unfold lib_size;cbn;lia|].
 cbn [roots];change(total(main proof(S p+lib_size f)::side proof(S p+lib_size f)(roots f(S p)a)))with(tokens(main proof(S p+lib_size f))+total(side proof(S p+lib_size f)(roots f(S p)a)));
 pose proof(code_budget proof(S p+lib_size f)(roots f(S p)a));specialize(IHf(S p)a);
 unfold lib_size,proof_size in *;cbn [CompactRecords.library_node CompactRecords.nodes]in *;lia. Qed.
Lemma text_length rs:length(text rs)=total rs.
Proof. induction rs;[reflexivity|];change(length(prefix(term a)++text rs)=tokens a+total rs);rewrite length_app,prefix_length,IHrs;reflexivity. Qed.
Print Assumptions argument_interval.
