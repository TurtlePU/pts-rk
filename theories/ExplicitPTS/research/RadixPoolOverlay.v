From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixParkRestart RadixPortUnion.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Source.
Variable b:nat.
Local Abbreviation T:=(RadixParkHost.label b).
Definition pool s:=@RadixParkHost.old b(@RadixFinalPorts.source b(@RadixMasterFeed.Front b(RadixSerialCatalogBank.pool s))).
Definition read(s:T):=match s with
 |RadixPortUnion.Left(@RadixFinalPorts.Old _ (RadixIndexJoin.Old(RadixPortUnion.Left(@RadixVerdictExecute.Base _(@RadixExecutePorts.Old _(@RadixMasterPorts.Source _(@RadixMasterFeed.Front _ (RadixSerialCatalogPorts.Front(RadixPoolSerial.Core(RadixPoolWidth.Old a))))))))))=>Some a|_=>None end.
Lemma reflect x:read(pool x)=Some x. Proof. reflexivity. Qed.
Lemma actual s x:read s=Some x->pool x=s.
Proof. unfold read;repeat lazymatch goal with |-context[match ?t with _=>_ end]=>destruct t;try discriminate end;intros E;now injection E as <-. Qed.
End Source.
Section Join.
Context {U:Set}(b:nat)(pin:RadixPoolHost.label->U)(view:U->option RadixPoolHost.label)(p:U->bool)(a:U->nat)(tab:U->U->option(graph@{Set Set Set Set} U nat)).
Hypotheses(pr:forall x,view(pin x)=Some x)(ex:forall s x,view s=Some x->pin x=s)
(pp:forall x,p(pin x)=RadixPoolHost.pos x)(aa:forall x,a(pin x)=RadixPoolHost.aux x).
(** Share the positive data in the preserved bank and its lookup tables.
    Every consumer keeps its own negative controls. *)
Definition supply u:=if p u then option_map(@pool b)(view u) else None.
Definition identify (t:RadixParkHost.label b):=if RadixParkHost.pos t then option_map pin(@read b t) else None.
Lemma pol u t:supply u=Some t->RadixParkHost.pos t=p u.
Proof. unfold supply;destruct(p u)eqn:P;try discriminate;destruct(view u)as[x|]eqn:V;try discriminate;intros E;injection E as <-;rewrite <-(@ex u x V),pp in P;exact P. Qed.
Lemma ar u t:supply u=Some t->RadixParkHost.aux t=a u.
Proof. unfold supply;destruct(p u);try discriminate;destruct(view u)as[x|]eqn:V;try discriminate;intros E;injection E as <-;rewrite <-(@ex u x V),aa;reflexivity. Qed.
Lemma decoded u t:supply u=Some t->identify t=Some u.
Proof. intro H;unfold identify;rewrite (@pol _ _ H);unfold supply in H;destruct(p u);try discriminate;destruct(view u)as[x|]eqn:V;try discriminate;injection H as <-;rewrite reflect;cbn;now rewrite(@ex u x V). Qed.
Lemma encoded t u:identify t=Some u->supply u=Some t.
Proof. unfold identify,supply;destruct(RadixParkHost.pos t)eqn:P;try discriminate;destruct(@read b t)as[x|]eqn:E;try discriminate;intros G;injection G as <-;rewrite <-(@actual b t x E)in P;change(RadixPoolHost.pos x=true)in P;rewrite pp,P,pr;cbn [option_map];now rewrite(@actual b t x E). Qed.
Definition label:=@RadixPortUnion.label(RadixParkHost.label b) U.
Definition old:=@RadixPortUnion.Left(RadixParkHost.label b) U.
Definition front:=RadixPortUnion.install supply.
Definition pos:=RadixPortUnion.pos(@RadixParkHost.pos b)p.
Definition aux:=RadixPortUnion.aux(@RadixParkHost.aux b)a.
Definition table:=RadixPortUnion.table supply identify(@RadixParkRestart.table b)tab.
Lemma mapped s:RadixPoolHost.pos s=true->front(pin s)=old(pool b s).
Proof. intro P;unfold front,RadixPortUnion.install,supply;now rewrite pp,P,pr. Qed.
Lemma compatible bound (H:rules_well_formed p a tab bound) l r x y h:supply l=Some x->supply r=Some y->tab l r=Some h->option_map(place old)(RadixParkRestart.table x y)=Some(place front h).
Proof. intros L R Hit;destruct(H _ _ _ Hit)as[_[N _]];unfold supply in R;now rewrite N in R. Qed.
Theorem signature k:rules_well_formed p a tab k->k<=24+S b->rules_well_formed pos aux table(24+S b).
Proof. intros WF B;apply(@RadixPortUnion.signature _ _ supply identify encoded _ _ _ _ _ _ pol ar k (24+S b));[apply RadixParkRestart.signature|exact WF|exact B]. Qed.
Lemma active k:rules_well_formed p a tab k->forall l r g,tab l r=Some g->table(front l)(front r)=Some(place front g).
Proof. intro WF;apply(@RadixPortUnion.installed_hit _ _ supply identify decoded _ _ (@compatible k WF)). Qed.
End Join.
Print Assumptions signature.
