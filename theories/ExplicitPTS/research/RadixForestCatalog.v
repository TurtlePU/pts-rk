From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetVector PRAMNames Intervals ClosedTarget RAMPortGraph.
From PTSrk.ExplicitPTS.research Require Import RadixForestPorts RadixForestRun.
From PTSrk.ExplicitPTS.research Require RadixSliceForest RadixInternBank RadixClassGroups RadixGroupOrder RadixCatalog SparseViewNames.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition names f rr t p:=map(fun z=>RadixClassGroups.name f rr(fst z))(OccurrenceViews.roots t p).
Definition rows f rr t p:=rev(field_inputs t p f(names f rr t p)).
Fixpoint owners {A:Set} f rr entries:term label A:=match entries with []=>c Empty[]|(t,p)::tl=>
 frame(field f p)(field f(p+ClosedTarget.size t))(row_wire(rows f rr t p))(owners f rr tl)end.
Fixpoint dirs {A:Set} f rr pin entries(tail:term label A):term label A:=match entries with []=>tail|(t,p)::tl=>
 pushdir f p(p+ClosedTarget.size t)(directory_contents f rr t p pin)(dirs f rr pin tl tail)end.
Definition blocks pin bank cap entries:=flat_map(fun z=>block(fst z)(snd z)pin bank cap)entries.
Definition mass entries:=fold_right(fun z s=>ClosedTarget.size(fst(z:tree*nat))+s)0 entries.
Definition admissible f rr cap(z:tree*nat):=let '(t,p):=z in
 Forall2(RadixClassGroups.aligned f rr)(OccurrenceViews.roots t p)(names f rr t p) /\
 Forall(fun k=>token_word k<2^f)(prefix t) /\ p+ClosedTarget.size t<2^f /\ClosedTarget.size t<=cap.
Lemma count_views t p pin bank cap:length(block t p pin bank cap)<=S(ClosedTarget.size t).
Proof. unfold block;rewrite length_map;unfold RadixCatalog.bundle,RadixCatalog.descriptors;cbn[length];rewrite length_map.
 destruct(RadixCatalog.groups_size(OccurrenceViews.roots t p))as[_ C0];rewrite OccurrenceViews.roots_count in C0;lia. Qed.
Lemma dirs_app {A:Set} f rr pin xs:forall ys(tail:term label A),dirs f rr pin(xs++ys)tail=dirs f rr pin xs(dirs f rr pin ys tail).
Proof. induction xs as[|[t p]xs IH];intros;[reflexivity|cbn[dirs List.app];now rewrite IH]. Qed.
Lemma step_fee f a s x u v:
 0<s->v<=S s->x<=(44*f+83)*s+17*f+53+2*v->u<=(61*f+140)*a+1->
 x+u<=(61*f+140)*(s+a)+1.
Proof. intros;nia. Qed.
Theorem lists {A:Set} f m rr pin (bank:list nat)cap xs:
 RadixInternKeys.valid f m rr->cap<2^f->Forall(admissible f rr cap)xs->
 forall suffix(ds o:term label A),exists d,RadixBackendWire.path pos table
 (walk(owners f rr xs)(field f pin)(field f(length bank))(field f 0)(field f cap)(atlas f suffix)ds o)d d
 (equation(c Done[atlas f(blocks pin bank cap(rev xs)++suffix);dirs f rr pin(rev xs)ds;field f pin;field f(length bank);field f 0;field f cap])o) /\
 d<=(61*f+140)*mass xs+1.
Proof. intros Good Cap All;induction All as[|[t p]xs Ok All IH];intros suffix ds o.
 - exists 1;split;[apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity|unfold mass;cbn[fold_right];lia].
 - destruct Ok as[Align[Safe[Range Size]]];set(e:=p+ClosedTarget.size t);set(block0:=block t p pin bank cap).
   set(ds1:=pushdir f p e(directory_contents f rr t p pin)ds).
   destruct(@one A f m rr t p pin bank cap(names f rr t p)suffix(owners f rr xs)ds o Good Align Safe Range Cap Size)as[d[P C0]].
   destruct(IH(block0++suffix)ds1 o)as[k[Q C1]];exists(d+k);split.
   + cbn[owners rev];rewrite dirs_app;unfold blocks;rewrite flat_map_app,<-app_assoc;cbn[flat_map fst snd];rewrite app_nil_r.
     eapply RadixBackendWire.link;[exact P|exact Q].
   + change(d+k<=(61*f+140)*(ClosedTarget.size t+mass xs)+1);eapply step_fee;
     [apply RadixSliceForest.positive|apply count_views|exact C0|exact C1].
Qed.
Lemma located_mass os:forall p,mass(RadixCatalog.located p os)=RadixCatalog.operands_size os.
Proof. induction os;intro p;[reflexivity|change(ClosedTarget.size a+mass(RadixCatalog.located(p+ClosedTarget.size a)os)=ClosedTarget.size a+RadixCatalog.operands_size os);now rewrite IHos]. Qed.
Lemma mass_append xs ys:mass(xs++ys)=mass xs+mass ys.
Proof. induction xs;[reflexivity|change(ClosedTarget.size(fst a)+mass(xs++ys)=ClosedTarget.size(fst a)+mass xs+mass ys);rewrite IHxs;lia]. Qed.
Lemma mass_rev xs:mass(rev xs)=mass xs.
Proof. induction xs;[reflexivity|cbn[rev];rewrite mass_append,IHxs;change(mass xs+(ClosedTarget.size(fst a)+0)=ClosedTarget.size(fst a)+mass xs);lia]. Qed.
Lemma blocks_exact os:let pin:=RadixCatalog.operands_size os in let bank:=RadixCatalog.catalog_bank os in let cap:=2^RadixCatalog.exponent os in
 blocks pin bank cap(RadixCatalog.located 0 os)=RadixCatalog.padded_atlas os.
Proof. intros pin bank cap;unfold blocks,block,RadixCatalog.padded_atlas,RadixCatalog.atlas_views,RadixCatalog.bundles;fold pin bank cap;
 generalize(RadixCatalog.located 0 os)as entries;intro entries;induction entries as[|[t i]entries IH];[reflexivity|cbn[flat_map fst snd map concat];now rewrite map_app,IH]. Qed.
Theorem whole {A:Set} f m rr os(o:term label A):
 let pin:=RadixCatalog.operands_size os in let bank:=RadixCatalog.catalog_bank os in let cap:=2^RadixCatalog.exponent os in
 let entries:=RadixCatalog.located 0 os in RadixInternKeys.valid f m rr->cap<2^f->Forall(admissible f rr cap)entries->
 exists d,RadixBackendWire.path pos table(walk(owners f rr(rev entries))(field f pin)(field f(length bank))(field f 0)(field f cap)(atlas f [])(c Empty[])o)d d
 (equation(c Done[atlas f(RadixCatalog.padded_atlas os);dirs f rr pin entries(c Empty[]);field f pin;field f(length bank);field f 0;field f cap])o) /\
 d<=(61*f+140)*pin+1.
Proof. intros pin bank cap entries Good Cap All;destruct(@lists A f m rr pin bank cap(rev entries)Good Cap(Forall_rev All)[](c Empty[])o)as[d[P C0]].
 rewrite rev_involutive,app_nil_r in P;unfold entries,pin,bank,cap in P;rewrite blocks_exact in P.
 unfold entries in C0;rewrite mass_rev,located_mass in C0;exists d;auto. Qed.
Print Assumptions whole.
