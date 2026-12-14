From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetVector PRAMNames Intervals ClosedTarget RAMPortGraph.
From PTSrk.ExplicitPTS.research Require Import RadixSliceRun.
From PTSrk.ExplicitPTS.research Require RadixSpanBank RadixGroupOrder RadixCatalog OccurrenceViews AdaptiveMarker.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition root_token t:=match t with rank n=>rank_token n|symbol n=>global_token n|index n=>index_token n|ClosedTarget.node op _ _=>binary_token op end.
Definition item f (name:tree->bits)(z:tree*nat):=let '(t,p):=z in Site(name t)p(p+ClosedTarget.size t)(digits f(token_word(root_token t))).
Definition items f name t p:=map(item f name)(OccurrenceViews.roots t p).
Fixpoint forest f name ts p:=match ts with []=>[]|t::tl=>items f name t p++forest f name tl(p+ClosedTarget.size t)end.
Definition moved n(z:tree*nat):=(fst z,n+snd z).
Lemma move t:forall p a,OccurrenceViews.roots t(a+p)=map(moved a)(OccurrenceViews.roots t p).
Proof. induction t;intros;try reflexivity;cbn[OccurrenceViews.roots map moved fst snd];rewrite map_app;f_equal;f_equal.
 - replace(S(a+p))with(a+S p)by lia;apply IHt1.
 - replace(S(a+p)+ClosedTarget.size t1)with(a+(S p+ClosedTarget.size t1))by lia;apply IHt2. Qed.
Lemma bounds t:forall p u q,In(u,q)(OccurrenceViews.roots t p)->p<=q /\ q+ClosedTarget.size u<=p+ClosedTarget.size t.
Proof. induction t;intros p u q H;cbn [OccurrenceViews.roots]in H;destruct H as[Eq|H];try contradiction;try solve[injection Eq as -> ->;lia].
 apply in_app_iff in H as[H|H];[destruct(IHt1 _ _ _ H)|destruct(IHt2 _ _ _ H)];cbn[ClosedTarget.size];lia. Qed.
Lemma positive(t:tree):0<ClosedTarget.size t. Proof. destruct t;cbn;lia. Qed.
Lemma positions f n t p:map start(items f n t p)=seq p(ClosedTarget.size t).
Proof. unfold items;rewrite map_map,<-RadixGroupOrder.occurrences_preorder;apply map_ext;intros[x i];reflexivity. Qed.
Lemma tree_words f n t:forall p,map token(items f n t p)=map(fun z=>digits f(token_word z))(prefix t).
Proof. induction t;intro p;try reflexivity;unfold items at 1;cbn[OccurrenceViews.roots map prefix];rewrite !map_app;f_equal;now rewrite <-IHt1 with(p:=S p),<-IHt2 with(p:=S p+ClosedTarget.size t1). Qed.
Lemma forest_words f n ts:forall p,map token(forest f n ts p)=map(fun z=>digits f(token_word z))(flat_map prefix ts).
Proof. induction ts;intro p;[reflexivity|cbn[forest flat_map];rewrite !map_app,tree_words,IHts;reflexivity]. Qed.
Lemma split_forest f n ts:forall ys p,forest f n(ts++ys)p=forest f n ts p++forest f n ys(p+RadixCatalog.operands_size ts).
Proof. induction ts;intros;[cbn;now rewrite Nat.add_0_r|cbn[forest List.app];rewrite IHts,<-app_assoc;f_equal;f_equal;f_equal;
 change(p+ClosedTarget.size a+RadixCatalog.operands_size ts=p+(ClosedTarget.size a+RadixCatalog.operands_size ts));lia]. Qed.
Lemma advance_app a xs:forall ys s,advance a(xs++ys)s=match advance a xs s with Some u=>advance a ys u|None=>None end.
Proof. induction xs;intros;cbn[advance List.app];[reflexivity|destruct(next a a0 s);auto]. Qed.
Lemma before a xs:Forall(fun z=>start z<a)xs->forall s,advance a xs s=Some s.
Proof. induction 1;intros;[reflexivity|cbn[advance];unfold next at 1,RadixSliceMath.region;rewrite (proj2(Nat.ltb_lt _ _)H);apply IHForall]. Qed.
Lemma below f n ts:forall p upper,p+RadixCatalog.operands_size ts<=upper->Forall(fun z=>start z<upper)(forest f n ts p).
Proof. induction ts;intros;[constructor|cbn[forest];apply Forall_app;split].
 - unfold items;rewrite Forall_map;apply Forall_forall;intros[t i]I;destruct(@bounds a p t i I);pose proof(positive t);change(i<upper);
   change(p+(ClosedTarget.size a+RadixCatalog.operands_size ts)<=upper)in H;lia.
 - apply IHts;change(p+(ClosedTarget.size a+RadixCatalog.operands_size ts)<=upper)in H;lia. Qed.
Lemma inside a k xs:Forall(fun z=>a<=start z<k)xs->forall i e rs gs acc,
 advance a xs(State k(Some(Owner i e rs))gs acc)=Some(State k(Some(Owner i e(rev(map(entry a)xs)++rs)))gs(rev(map token xs)++acc)).
Proof. induction 1 as[|z xs Z All IH];intros;[reflexivity|].
 cbn[advance map rev];unfold next at 1,RadixSliceMath.region;cbn[bound current completed base limit occurrences text];
 rewrite(proj2(Nat.ltb_ge _ _)(proj1 Z)),(proj2(Nat.eqb_neq(start z) k)ltac:(lia));rewrite <-!app_assoc;cbn[List.app];apply IH. Qed.
Definition stash(cur:option owner)gs:=match cur with Some h=>h::gs|None=>gs end.
Definition record (name:tree->bits)(z:tree*nat):occurrence:=(name(fst z),(snd z,snd z+ClosedTarget.size(fst z))).
Definition owned name t p:=Owner p(p+ClosedTarget.size t)(rev(map(record name)(OccurrenceViews.roots t p))).
Lemma shift_entries f n t p a:map(entry a)(items f n t(a+p))=map(record n)(OccurrenceViews.roots t p).
Proof. unfold items;rewrite move,!map_map;apply map_ext;intros[x j];unfold entry,item,moved,record;cbn[start last id fst snd];f_equal;f_equal;lia. Qed.
Lemma one f n t a p cur gs acc:advance a(items f n t(a+p))(State(a+p)cur gs acc)=
 Some(State(a+p+ClosedTarget.size t)(Some(owned n t p))(stash cur gs)(rev(map token(items f n t(a+p)))++acc)).
Proof. set(all:=items f n t(a+p));assert(Pos:map start all=seq(a+p)(ClosedTarget.size t))by apply positions.
 assert(Shift:map(entry a)all=map(record n)(OccurrenceViews.roots t p))by apply shift_entries.
 assert(Head:exists tl,all=item f n(t,a+p)::tl)by(destruct t;eexists;reflexivity).
 destruct Head as[tl H];rewrite H in Pos,Shift|-*;unfold owned;rewrite <-Shift;cbn[map rev].
 assert(Rng:Forall(fun z=>a<=start z<a+p+ClosedTarget.size t)tl).
 { apply Forall_forall;intros z Z;assert(I:In(start z)(map start tl))by now apply in_map.
   assert(Src:In(start z)(seq(a+p)(ClosedTarget.size t)))by(rewrite <-Pos;now right).
   apply in_seq in Src;lia. }
 cbn[advance];unfold next at 1,RadixSliceMath.region;cbn[item start last id token bound current completed text];rewrite (proj2(Nat.ltb_ge(a+p)a)ltac:(lia)),Nat.eqb_refl.
 rewrite <-!app_assoc;cbn[List.app];replace(a+p-a)with p by lia;replace(a+p+ClosedTarget.size t-a)with(p+ClosedTarget.size t)by lia.
 pose proof(@inside a(a+p+ClosedTarget.size t)tl Rng p(p+ClosedTarget.size t)[entry a(item f n(t,a+p))](stash cur gs)(token(item f n(t,a+p))::acc))as P.
 exact P.
Qed.
Fixpoint owned_forest name ts p:=match ts with []=>[]|t::tl=>owned name t p::owned_forest name tl(p+ClosedTarget.size t)end.
Lemma owner_batch f n ts a:forall p cur gs acc,
 let finish:=p+RadixCatalog.operands_size ts in
 advance a(forest f n(ts++[AdaptiveMarker.marker])(a+p))(State(a+p)cur gs acc)=
 Some(State(a+finish+1)(Some(owned n AdaptiveMarker.marker finish))(rev(owned_forest n ts p)++stash cur gs)
 (rev(map token(forest f n(ts++[AdaptiveMarker.marker])(a+p)))++acc)).
Proof. induction ts as[|t ts IH];intros p cur gs acc top.
 - unfold top;change(RadixCatalog.operands_size [])with 0;rewrite Nat.add_0_r;cbn[forest List.app owned_forest rev];rewrite app_nil_r;apply one.
 - cbn[forest List.app owned_forest rev];rewrite advance_app,one.
   rewrite !map_app,rev_app_distr,<-!app_assoc;cbn[List.app].
   replace(a+p+ClosedTarget.size t)with(a+(p+ClosedTarget.size t))by lia.
   pose proof(IH(p+ClosedTarget.size t)(Some(owned n t p))(stash cur gs)(rev(map token(items f n t(a+p)))++acc))as P;cbn zeta in P.
   unfold top;change(RadixCatalog.operands_size(t::ts))with(ClosedTarget.size t+RadixCatalog.operands_size ts);
   replace (p+(ClosedTarget.size t+RadixCatalog.operands_size ts))
     with (p+ClosedTarget.size t+RadixCatalog.operands_size ts) by lia.
   exact P.
Qed.
Print Assumptions owner_batch.

Lemma flatten f n ts:forall p,forest f n ts p=map(item f n)(RadixSpanBank.sites p ts).
Proof. induction ts;intro p;[reflexivity|cbn[forest];change(items f n a p++forest f n ts(p+ClosedTarget.size a)=
 map(item f n)(OccurrenceViews.roots a p++RadixSpanBank.sites(p+ClosedTarget.size a)ts));now rewrite map_app,IHts]. Qed.
Lemma forest_end ts:forall p t i,In(t,i)(RadixSpanBank.sites p ts)->i+ClosedTarget.size t<=p+RadixCatalog.operands_size ts.
Proof. induction ts as[|h ts IH];intros p t i InS;[contradiction|].
 change(In(t,i)(OccurrenceViews.roots h p++RadixSpanBank.sites(p+ClosedTarget.size h)ts))in InS;apply in_app_iff in InS as[InS|InS];
 change(i+ClosedTarget.size t<=p+(ClosedTarget.size h+RadixCatalog.operands_size ts)).
 - destruct(@bounds h p t i InS);lia.
 - specialize(IH _ _ _ InS);lia. Qed.
Lemma fits f name ts:RadixCatalog.operands_size ts<2^f->
 Forall(fun z=>length(name(fst z))=f)(RadixSpanBank.sites 0 ts)->Forall(valid f)(forest f name ts 0).
Proof. intros Cap Width;rewrite flatten,Forall_map;apply Forall_forall;intros[t i]Elt;specialize(proj1(Forall_forall _ _)Width _ Elt)as Wd;
 pose proof(@forest_end ts 0 t i Elt);unfold valid;cbn[item start last id token];split;[lia|];split;[lia|];split;[exact Wd|apply digits_length]. Qed.
Definition operand_words f os:=map(fun z=>digits f(token_word z))(RadixCatalog.catalog_text os).
Definition result f name a os:=let pin:=RadixCatalog.operands_size os in State(a+pin+1)
 (Some(owned name AdaptiveMarker.marker pin))(rev(owned_forest name os 0))(rev(operand_words f os)).
Lemma segmentation f n es os:let a:=RadixCatalog.operands_size es in
 advance a(forest f n(es++os++[AdaptiveMarker.marker])0)(State a None [] [])=Some(result f n a os).
Proof. intro a;rewrite split_forest,advance_app,before by(apply below;unfold a;lia).
 pose proof(@owner_batch f n os a 0 None [] [])as P;cbn zeta in P;rewrite Nat.add_0_r in P.
 rewrite forest_words,flat_map_app,?app_nil_r in P.
 exact P. Qed.
Theorem segment {U:Set} f n es os(o:term RadixSliceRows.label U):let ts:=es++os++[AdaptiveMarker.marker] in let a:=RadixCatalog.operands_size es in
 RadixCatalog.operands_size ts<2^f->Forall(fun z=>length(n(fst z))=f)(RadixSpanBank.sites 0 ts)->
 exists d,RadixSliceRows.W.path RadixSliceRows.pos RadixSliceRows.table (run f a(forest f n ts 0)(State a None [] [])o)d d(out f a(result f n a os)o) /\
 d<=(7*f+15)*RadixCatalog.operands_size ts+5.
Proof. intros ts a Cap Width;assert(A:a<2^f).
 { unfold a;unfold ts in Cap;rewrite <-!RadixCatalog.flat_prefix_length,!flat_map_app,!length_app in Cap;
   rewrite <-RadixCatalog.flat_prefix_length;lia. }
 destruct(@execute U f a(forest f n ts 0)(@fits f n ts Cap Width)A(State a None [] [])(result f n a os)o A(segmentation f n es os))as[d[P C]].
 exists d;split;[exact P|];pose proof(f_equal (@length bits)(forest_words f n ts 0))as L;rewrite !length_map,RadixCatalog.flat_prefix_length in L;
 rewrite L in C;cbn[text length]in C;lia. Qed.
Print Assumptions segment.
