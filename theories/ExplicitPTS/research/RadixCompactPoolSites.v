From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMDeclarations ClosedTarget CompactMachine CompactScope CompactRecords RecordRequests.
From PTSrk.ExplicitPTS.research Require RadixPoolSites RadixPoolPlacement RadixPoolHeadFacts RadixArgumentLayout RadixOperands.
Import ListNotations.
Set Implicit Arguments.
Local Notation labels:=RadixArgumentLayout.labels.
Local Notation records:=RadixArgumentLayout.records.
Local Notation inline_:=RadixPoolSites.inline_at.
Local Notation sites:=RadixPoolSites.file_at.
Local Notation stmt:=RadixPoolHeadFacts.stmt.
Lemma inline_field c:forall p q A B f a,In(q,application_code A B f a)(labels c p)->In(true,S q+RadixArgumentLayout.raw_size A)(inline_ c p).
Proof. induction c;intros p q t u f a H;cbn [labels]in H;destruct H as[Root|Ch].
 all:try solve[inversion Root;subst;left;reflexivity|contradiction].
 all:cbn[inline_];try solve[eapply IHc;exact Ch].
 all:apply in_app_or in Ch as[Left|Right];try right;apply in_or_app;[left;eapply IHc1;exact Left|right;eapply IHc2;exact Right]. Qed.
Lemma inline_file f:forall p q A B k a,In(q,application_code A B k a)(records f p)->In(true,S q+RadixArgumentLayout.raw_size A)(sites f p).
Proof. induction f;intros p q A B k a H;[contradiction|];cbn[records]in H;cbn[sites];apply in_app_or in H as[H|H];apply in_or_app;right;apply in_or_app;[left;eapply inline_field;exact H|right;eapply IHf;exact H]. Qed.
Definition in_decl xs ps p t:=match t with ClosedTarget.node prod_tag A B=>
 In(false,child xs p 0)ps /\In(true,child xs p 1)ps /\closed 0 A|_=>True end.
Lemma extend xs ps qs p t:incl ps qs->in_decl xs ps p t->in_decl xs qs p t.
Proof. destruct t as[| | |[| |]a b];cbn[in_decl];firstorder. Qed.
Theorem statement xs f:forall p n id,placed xs p(library_node f)->scoped_file f=true->p+CompactScope.entries f=n->id<CompactScope.entries f->
 exists t,placed xs(stmt xs n id)(raw_node t) /\in_decl xs(sites f p)(stmt xs n id)t.
Proof. induction f as[|prev IH c ty];intros p n id X Scope Count Small;[cbn[CompactScope.entries]in Small;lia|].
 cbn[scoped_file]in Scope;repeat rewrite andb_true_iff in Scope;destruct Scope as[[Old Code] Ty];pose proof(children_placed _ _ _ X)as Kids;cbn[library_node children_of situated]in Kids;destruct Kids as[Prior[Proof[Type_ _]]].
 destruct(Nat.eq_dec id(CompactScope.entries prev))as[->|Before].
 - assert(Root:stmt xs n(CompactScope.entries prev)=S p+RadixArgumentLayout.lib_size prev+RadixArgumentLayout.proof_size c).
   { unfold stmt,statement_address,proof_address,entry_address;replace(0+(n-S(CompactScope.entries prev)))with p by(cbn[CompactScope.entries]in Count;lia);rewrite(located_end _ _ _ Prior),(located_end _ _ _ Proof);reflexivity. }
   exists ty;rewrite Root;split;[exact Type_|];destruct ty as[| | |[| |]a b];try exact I.
   destruct(@RadixPoolHeadFacts.children _ _ a b Type_)as[D B];unfold in_decl;fold(RadixArgumentLayout.lib_size prev)(RadixArgumentLayout.proof_size c)in D,B;rewrite D,B;cbn[sites RadixPoolSites.declared_at List.app In];cbn[scoped_tree]in Ty;apply andb_true_iff in Ty as[A _];repeat split;try tauto;eapply RadixOperands.scoped_closed;exact A.
 - destruct(IH(S p)n id Prior Old ltac:(cbn[CompactScope.entries]in Count;lia)ltac:(cbn[CompactScope.entries]in Small;lia))as[t[Here Decl]];exists t;split;[exact Here|eapply extend;[|exact Decl];cbn[sites];intros z Z;apply in_or_app;right;apply in_or_app;now right]. Qed.
Print Assumptions inline_file.
Print Assumptions statement.
