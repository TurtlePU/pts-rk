From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixCompactRelease RadixPoolEmit.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive material:Set:=Memory(s:RadixRAMTrie.label)|Item(x:RadixPoolEmit.item).
Definition request x:=match x with RadixPoolEmit.Nil=>RadixResolvePorts.Nil|RadixPoolEmit.Guard b=>RadixResolvePorts.Guard b|RadixPoolEmit.Applied b=>RadixResolvePorts.Applied b end.
Definition item x:=match x with RadixResolvePorts.Nil=>RadixPoolEmit.Nil|RadixResolvePorts.Guard b=>RadixPoolEmit.Guard b|RadixResolvePorts.Applied b=>RadixPoolEmit.Applied b end.
Definition positive x:=match x with Memory s=>RadixRAMTrie.pos s|Item _=>true end.
Definition arity x:=match x with Memory s=>RadixRAMTrie.aux s|Item i=>RadixPoolEmit.aux(RadixPoolEmit.I i)end.
Section Parent.
Variable b:nat.
Local Abbreviation L:=(RadixCompactRelease.label b).
Definition parent x:=match x with Memory m=>@RadixCompactRelease.final b(@RadixFinalPorts.source b(@RadixMasterFeed.Front b(RadixVerdictExecute.side m)))
 |Item r=>@RadixCompactRelease.resolver b(RadixResolvePorts.In(request r))end.
Definition item_view(x:RadixParkHost.label b):=match x with RadixPortUnion.Left(@RadixFinalPorts.Old _(RadixIndexJoin.Old(RadixPortUnion.Right(RadixResolvePorts.In z))))=>Some z|_=>None end.
Definition mem_view(x:RadixParkHost.label b):=match @RadixPoolOverlay.read b x with Some(RadixPoolHost.K(RadixPositionPorts.Mem m))=>Some m|_=>None end.
Definition view(x:L):=match x with @RadixCompactRelease.Old _(RadixPortUnion.Left k)=>
 match mem_view k with Some m=>Some(Memory m)|None=>option_map(fun s=>Item(item s))(item_view k)end|_=>None end.
Lemma reflected s:view(parent s)=Some s.
Proof. destruct s as[m|i];[reflexivity|destruct i;reflexivity]. Qed.
Lemma item_exact k s:item_view k=Some s->parent(Item(item s))=@RadixCompactRelease.Old b(@RadixCompactWidthHost.base b k).
Proof. unfold item_view;repeat lazymatch goal with |-context[match ?t with _=>_ end]=>destruct t;try discriminate end;intros E;injection E as <-;repeat match goal with z:RadixResolvePorts.request|-_=>destruct z end;reflexivity. Qed.
Lemma mem_exact k s:mem_view k=Some s->parent(Memory s)=@RadixCompactRelease.Old b(@RadixCompactWidthHost.base b k).
Proof. unfold mem_view;destruct(@RadixPoolOverlay.read b k)as[[x|x|x]|]eqn:E;try discriminate;destruct x as[x|m|x];try discriminate;intros H;injection H as <-;rewrite <-(@RadixPoolOverlay.actual b k _ E);reflexivity. Qed.
Lemma inverse x s:view x=Some s->parent s=x.
Proof. destruct x as[[x|x]|k];try discriminate;cbn [view];destruct(mem_view x)as[m|]eqn:M;[intros K;injection K as <-;apply mem_exact,M|].
 destruct(item_view x)as[d|]eqn:D;try discriminate;intros K;injection K as <-;apply item_exact,D. Qed.
Lemma pol s:RadixCompactRelease.pos(parent s)=positive s. Proof. destruct s as[m|r];[reflexivity|destruct r;reflexivity]. Qed.
Lemma degree s:RadixCompactRelease.aux(parent s)=arity s. Proof. destruct s as[m|r];[reflexivity|destruct r;reflexivity]. Qed.
End Parent.
Section Join.
Context {U:Set}(b:nat)(pin:material->U)(viewU:U->option material)(p:U->bool)(a:U->nat)(tab:U->U->option(graph@{Set Set Set Set} U nat)).
Hypotheses(pr:forall x,viewU(pin x)=Some x)(ex:forall s x,viewU s=Some x->pin x=s)(pp:forall x,p(pin x)=positive x)(aa:forall x,a(pin x)=arity x).
Definition provide u:=if p u then option_map(parent b)(viewU u)else None.
Definition identify (t:RadixCompactRelease.label b):=if RadixCompactRelease.pos t then option_map pin(view t)else None.
Lemma same_pol u t:provide u=Some t->RadixCompactRelease.pos t=p u.
Proof. unfold provide;destruct(p u)eqn:P;try discriminate;destruct(viewU u)as[x|]eqn:V;try discriminate;intros E;injection E as <-;rewrite <-(@ex u x V),pp in P;rewrite pol;exact P. Qed.
Lemma same_aux u t:provide u=Some t->RadixCompactRelease.aux t=a u.
Proof. unfold provide;destruct(p u);try discriminate;destruct(viewU u)as[x|]eqn:V;try discriminate;intros E;injection E as <-;rewrite <-(@ex u x V),aa;apply degree. Qed.
Lemma decoded u t:provide u=Some t->identify t=Some u.
Proof. intro H;unfold identify;rewrite (@same_pol _ _ H);unfold provide in H;destruct(p u);try discriminate;destruct(viewU u)as[x|]eqn:V;try discriminate;injection H as <-;rewrite reflected;cbn;now rewrite(@ex u x V). Qed.
Lemma encoded t u:identify t=Some u->provide u=Some t.
Proof. unfold identify,provide;destruct(RadixCompactRelease.pos t)eqn:P;try discriminate;destruct(view t)as[x|]eqn:E;try discriminate;intros G;injection G as <-;rewrite <-(@inverse b t x E),pol in P;rewrite pp,P,pr;cbn[option_map];now rewrite(@inverse b t x E). Qed.
Definition label:=@RadixPortUnion.label(RadixCompactRelease.label b) U.
Definition old:=@RadixPortUnion.Left(RadixCompactRelease.label b) U.
Definition front:=RadixPortUnion.install provide.
Definition pos:=RadixPortUnion.pos(@RadixCompactRelease.pos b)p.
Definition aux:=RadixPortUnion.aux(@RadixCompactRelease.aux b)a.
Definition table:=RadixPortUnion.table provide identify(@RadixCompactRelease.table b)tab.
Lemma common x:positive x=true->front(pin x)=old(parent b x).
Proof. intro P;unfold front,RadixPortUnion.install,provide;now rewrite pp,P,pr. Qed.
Lemma compatible bound (H:rules_well_formed p a tab bound) l r x y h:provide l=Some x->provide r=Some y->tab l r=Some h->option_map(place old)(RadixCompactRelease.table x y)=Some(place front h).
Proof. intros L R Hit;destruct(H _ _ _ Hit)as[_[N _]];unfold provide in R;now rewrite N in R. Qed.
Theorem signature k:rules_well_formed p a tab k->rules_well_formed pos aux table(Nat.max(24+S b)k).
Proof. intro WF;eapply RadixPortUnion.signature with(k:=k);[apply encoded|apply same_pol|apply same_aux| |exact WF|apply Nat.le_max_r].
 intros x y z E;destruct(@RadixCompactRelease.signature b _ _ _ E)as[P[N[F[B[Ar Z]]]]];repeat split;try assumption;lia. Qed.
Lemma active k:rules_well_formed p a tab k->forall l r g,tab l r=Some g->table(front l)(front r)=Some(place front g).
Proof. intro WF;apply(@RadixPortUnion.installed_hit _ _ provide identify decoded _ _ (@compatible k WF)). Qed.
End Join.
Print Assumptions signature.
