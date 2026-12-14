From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetVector PRAMNames Intervals ClosedTarget RAMPortGraph RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixBundleHost RadixBundleRun.
From PTSrk.ExplicitPTS.research Require RadixGroupRelease RadixClassGroups RadixGroupOrder RadixInternBank RadixViewCatalog RadixSpanBank RadixCatalog SparseViewNames.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module C0:=RadixClassGroups.
Module V:=RadixViewCatalog.
Definition named (id:ClosedTarget.tree->G.bits)(g:ClosedTarget.tree*list nat):group:=(id(fst g),V.intervals(fst g)(snd g)).
Definition located f rr t p:=map(named(C0.name f rr))(RadixCatalog.group_roots(OccurrenceViews.roots t p)).
Lemma encode f id z:encode_group f(named id z)=C0.group f id z.
Proof. destruct z as[x ps];unfold encode_group,named,C0.group,args,V.intervals;cbn[fst snd];rewrite map_map;reflexivity. Qed.
Lemma lengths_match gs id:mass(map(named id)gs)=RadixCatalog.mass gs.
Proof. induction gs as[|[x ps]gs IH];[reflexivity|];change(length(V.intervals x ps)+mass(map(named id)gs)=length ps+RadixCatalog.mass gs).
 unfold V.intervals;now rewrite length_map,IH. Qed.
Lemma rows_ordered f rr t p:Forall(fun z:group=>P.ordered p(p+ClosedTarget.size t)(snd z))(located f rr t p).
Proof. apply Forall_map,Forall_forall;intros[x ps]H;pose proof(@RadixGroupOrder.member_hits _ x ps(RadixGroupOrder.keys_unique _)H)as E.
 change(P.ordered p(p+ClosedTarget.size t)(V.intervals x ps));rewrite <-E,RadixGroupOrder.lookup_hits;apply V.disjoint. Qed.
Lemma catalog_views f rr t start pin(bank:list nat)cap:
 material pin start(start+ClosedTarget.size t)(length bank)cap []::views pin start(start+ClosedTarget.size t)(length bank)cap(located f rr t start)=
 map(SparseViewNames.pad_view bank cap)(RadixCatalog.bundle pin(t,start)).
Proof. unfold RadixCatalog.bundle,RadixCatalog.descriptors;cbn[map]. f_equal.
 - unfold material,P.gaps;replace(start+ClosedTarget.size t-start)with(ClosedTarget.size t)by lia;reflexivity.
 - unfold views,located;rewrite !map_map;apply map_ext;intros[x ps];unfold named,material;cbn[snd fst];rewrite V.pieces;reflexivity.
Qed.
Lemma ground_gword {A B:Set}(s:A->term label B)bs:sub_term s(rename Groups(@G.word A bs))=gword bs.
Proof. induction bs;[reflexivity|change(node(Groups(G.K(G.T.Bit a)))[sub_term s(rename Groups(G.word bs))]=node(Groups(G.K(G.T.Bit a)))[gword bs]);now rewrite IHbs]. Qed.
Lemma ground_hits {A B:Set}(s:A->term label B)xs:sub_term s(rename Groups(@G.hits A xs))=rename Groups(@G.hits B xs).
Proof. induction xs as[|[a b]xs IH];[reflexivity|change(g G.Key[g G.Bounds[sub_term s(rename Groups(G.word a));sub_term s(rename Groups(G.word b))];sub_term s(rename Groups(G.hits xs))]=g G.Key[g G.Bounds[gword a;gword b];rename Groups(G.hits xs)]);now rewrite !ground_gword,IH]. Qed.
Lemma ground_groups {A B:Set}(s:A->term label B)xs:sub_term s(rename Groups(@RadixGroupRelease.entries A xs))=rename Groups(@RadixGroupRelease.entries B xs).
Proof. induction xs as[|[a hs]xs IH];[reflexivity|];change(g G.Entry[sub_term s(rename Groups(G.word a));sub_term s(rename Groups(G.hits hs));sub_term s(rename Groups(RadixGroupRelease.entries xs))]=
 g G.Entry[gword a;rename Groups(G.hits hs);rename Groups(RadixGroupRelease.entries xs)]);now rewrite ground_gword,ground_hits,IH. Qed.
Definition callback {A:Set} f start limit pin pad cap(o:term label A):=c Start[header f start limit pad;field f pin;field f cap;o].
Definition input {A:Set} f t start pin pad cap ids(o:term label A):=
 graft Groups(fun _:unit=>callback f start(start+ClosedTarget.size t)pin pad cap o)
 (RadixGroupRelease.start(combine ids(map(RadixSpanBank.interval_at f)(OccurrenceViews.roots t start)))(var tt)).
Definition output {A:Set} f rr t start pin(bank:list nat)cap(o:term label A):=
 let limit:=start+ClosedTarget.size t in let gs:=located f rr t start in
 returned(atlas f(map(SparseViewNames.pad_view bank cap)(RadixCatalog.bundle pin(t,start))))
 (directory f((None,measure pin start limit [])::lengths_ pin start limit gs))(header f start limit(length bank))(field f pin)(field f cap)o.
Theorem operand {A:Set} f m rr t start pin (bank:list nat) cap ids(o:term label A):
 RadixInternKeys.valid f m rr->Forall2(C0.aligned f rr)(OccurrenceViews.roots t start)ids->
 Forall(fun z=>PRAMNames.token_word z<2^f)(Intervals.prefix t)->start+ClosedTarget.size t<2^f->cap<2^f->ClosedTarget.size t<=cap->
 exists d,W.path pos table(input f t start pin(length bank)cap ids o)d d(output f rr t start pin bank cap o) /\ d<=(44*f+83)*ClosedTarget.size t+17*f+46.
Proof. intros Good All Safe Bound Cap Size;set(gs:=located f rr t start);set(limit:=start+ClosedTarget.size t).
 assert(Fit:Forall(fun z=>Forall(fun s=>token_word s<2^f)(prefix(fst z)))(OccurrenceViews.roots t start)).
 { pose proof(@RadixInternBank.subtree_fields _ t Safe)as FS;rewrite(@RadixInternBank.source_roots t start),Forall_map in FS;exact FS. }
 destruct(@C0.named_groups unit f m rr _ ids(var tt)Good All Fit)as[d[Path B]];rewrite OccurrenceViews.roots_count in B.
 set(o1:=callback f start limit pin(length bank)cap o).
 pose proof(@W.transferred _ _ _ _ Groups(fun _:unit=>o1)G.pos pos G.table table(fun _=>eq_refl)groups_table _ _ _ _ Path)as GroupsRun.
 assert(Enc:map(encode_group f)gs=map(C0.group f(C0.name f rr))(RadixCatalog.group_roots(OccurrenceViews.roots t start))).
 { unfold gs,located;rewrite map_map;apply map_ext;intro z;apply encode. }
 rewrite <-Enc in GroupsRun;change(W.path pos table(input f t start pin(length bank)cap ids o)d d
  (equation(g G.Collected[sub_term(fun _:unit=>o1)(rename Groups(RadixGroupRelease.entries(map(encode_group f)gs)))])o1))in GroupsRun.
 rewrite ground_groups in GroupsRun.
 destruct(@bundle A f gs start limit pin(length bank)cap o (@rows_ordered f rr t start)ltac:(unfold limit;lia)Bound Cap ltac:(unfold limit;lia))as[e[Views E]].
 exists(d+e);split.
 - eapply W.link;[exact GroupsRun|];unfold finish in Views;unfold output;fold limit gs;rewrite <-(catalog_views f rr t start pin bank cap);exact Views.
 - rewrite total in E;unfold gs,located in E;rewrite lengths_match,length_map in E.
   destruct(RadixCatalog.groups_size(OccurrenceViews.roots t start))as[M K];rewrite OccurrenceViews.roots_count in M,K;rewrite M in E.
   pose proof(Nat.mul_le_mono_l _ _ (17*f+40)K);nia.
Qed.
Print Assumptions operand.
