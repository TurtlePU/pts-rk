From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool btauto.Btauto Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMCode CompactMachine CompactScope CompactRecords RAMScopeFields TreeEncoding TreeFramed TreeScopeInput.
Import ListNotations.
Set Implicit Arguments.
Inductive command:=Fetch|Under|Leave|Export.
Definition children t : list command:=match t with
 |rPi|rLam|ePi=>[Fetch;Under;Fetch;Leave]
 |eLam=>[Fetch;Under;Fetch;Fetch;Leave]
 |eApp=>[Fetch;Under;Fetch;Leave;Fetch;Fetch]
 |Framing.entry=>[Fetch;Fetch;Fetch;Export]
 |cExtend=>[Fetch;Fetch;Under]
 |_=>map(fun _=>Fetch)(snd(layout t)) end.

Record cursor:=Here{ jobs:list command; input:list(option tag); globals:nat; locals:nat; valid:bool }.
Inductive one : cursor->cursor->Prop:=
| fetch t ks xs g h b:one (Here(Fetch::ks)(Some t::xs)g h b)
     (Here(children t++ks)xs g h (b && local_check g h t))
| enter ks xs g h b:one(Here(Under::ks)xs g h b)(Here ks xs g (S h)b)
| exit ks xs g h b:one(Here(Leave::ks)xs g(S h)b)(Here ks xs g h b)
| export ks xs g h b:one(Here(Export::ks)xs g h b)(Here ks xs(S g)h b).
Inductive run : cursor->nat->cursor->Prop:=idle c:run c 0 c
 |step c m n z:one c m->run m n z->run c (S n)z.
Lemma follow c m n:run c n m->forall z d,run m d z->run c(n+d)z.
Proof. induction 1;intros;cbn;[assumption|eapply step;eauto]. Qed.
Definition reaches c m:=exists n,run c n m.
Lemma advance c m:one c m->forall z,reaches m z->reaches c z.
Proof. intros H z [n R];exists(S n);eapply step;eassumption. Qed.
Lemma join c m:reaches c m->forall z,reaches m z->reaches c z.
Proof. intros [n L] z [k R];exists(n+k);eapply follow;eassumption. Qed.
Lemma done c:reaches c c.
Proof. exists 0;constructor. Qed.
Definition load c:=8*length(input c)+length(jobs c).
Lemma one_cost a b:one a b->S(load b)<=load a.
Proof.
 destruct 1;unfold load;cbn [jobs input length];rewrite ?length_app;try lia.
 assert(length(children t)<=6)by(destruct t;cbn;lia);lia.
Qed.
Lemma no_overrun c d z:run c d z->d+load z<=load c.
Proof. induction 1;[lia|pose proof(one_cost H);lia]. Qed.

Definition handles x g h g' h' flag:=forall jobs rest b,
 reaches (Here(Fetch::jobs)(spell x rest)g h b)(Here jobs rest g' h' (b && flag)).
Ltac fetch_head:=eapply advance;[constructor|];cbn [children layout map snd List.app local_check].
Ltac admin:=eapply advance;[first[apply enter|apply exit|apply export]|].
Ltac equal_end:=match goal with |-reaches (Here ?ks ?rs ?g ?h ?b)(Here ?ks ?rs ?g ?h ?z)=>
  replace z with b by btauto;apply done end.
Ltac child X:=eapply join;[apply X|].
Lemma raw_tree t:forall g h,handles (raw_node t) g h g h (scoped_tree g h t).
Proof.
 induction t as [r|i|i|o a L b R];intros g h ks rs flag;destruct o || idtac;
 cbn [raw_node spell scoped_tree scoped_name ClosedTarget.under];fetch_head;
 try solve[equal_end].
 all:child L;try admin;child R;try admin;equal_end.
Qed.
Lemma arrow_list xs:forall g h,handles (arrows_node xs)g h g h (forallb(fun x=>scoped_tree g h(snd x))xs).
Proof.
 induction xs as[|[p t] xs IH];intros g h ks rs flag;cbn [arrows_node forallb snd spell];fetch_head;[equal_end|].
 child raw_tree;child IH;equal_end.
Qed.
Lemma trail_tree p g h:handles (trail_node p)g h g h(scoped_path g h p).
Proof.
 destruct p as[t xs];intros ks rs flag;unfold scoped_path;cbn [trail_node fst snd spell];fetch_head.
 child raw_tree;child arrow_list;equal_end.
Qed.
Lemma proof_tree c:lexical_code c->forall g h,handles (proof_node c)g h g h(scoped_code g h c).
Proof.
 induction c;intro Lex;cbn [lexical_code] in Lex;try match type of Lex with _ /\ _=>destruct Lex as [LX LY] end;intros g h ks rs flag.
 - destruct name;try contradiction;cbn [proof_node spell scoped_code scoped_name];fetch_head;equal_end.
 - cbn [proof_node spell scoped_code];fetch_head;equal_end.
 - cbn [proof_node spell scoped_code];fetch_head;child (IHc1 LX);admin;child (IHc2 LY);admin;equal_end.
 - cbn [proof_node spell scoped_code];fetch_head;child (IHc1 LX);admin;child raw_tree;child (IHc2 LY);admin;equal_end.
 - cbn [proof_node spell scoped_code];fetch_head;child raw_tree;admin;child raw_tree;admin;child (IHc1 LX);child (IHc2 LY);equal_end.
 - cbn [proof_node spell scoped_code];fetch_head;child (IHc1 LX);child (IHc2 LY);child trail_tree;child trail_tree;equal_end.
 - cbn [proof_node spell scoped_code];fetch_head;child (IHc Lex);equal_end.
Qed.
Lemma file_tree f:lexical_file f->handles(library_node f)0 0 (CompactScope.entries f)0(scoped_file f).
Proof.
 induction f as[|prev IH c T];intro Lex;intros ks rs flag;cbn[entries scoped_file library_node spell];fetch_head.
 - equal_end.
 - destruct Lex as[LP LC];child(IH LP);child(proof_tree c LC);child raw_tree;admin;equal_end.
Qed.
Lemma context_tree d:lexical_context d->handles(original_context d)0 0 0(length(forward d))(valid_decls d).
Proof.
 induction d as[|d IH c];intro Lex;intros ks rs flag;cbn [original_context spell forward valid_decls length];fetch_head.
 - equal_end.
 - destruct Lex as[LD LC];child(IH LD);child(proof_tree c LC);admin.
   rewrite length_app;cbn [length];replace(length(forward d)+1)with(S(length(forward d)))by lia;equal_end.
Qed.
Lemma claim_tree q:TreeFramed.lexical(Claim q)->handles(original q)0 0 0(length(forward (RAMCode.declarations q)))(TreeScopeInput.valid q).
Proof.
 destruct q as[h d c T];intros [LD LC] ks rs flag;unfold original,TreeScopeInput.valid;cbn [declarations RAMCode.proof target spell];
 rewrite telescope_checked;fetch_head;child(context_tree d LD);child(proof_tree c LC);child raw_tree;equal_end.
Qed.
Print Assumptions file_tree.
Print Assumptions claim_tree.
