From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector PRAMNames Intervals ClosedTarget RAMPortGraph.
From PTSrk.ExplicitPTS.research Require Import RadixOrdinaryJobHost RadixOrdinaryPiSteps RadixOrdinaryPiRun RadixOrdinaryFileRows.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryLookup RadixOrdinaryRecords RadixPositionTable RadixSpanBank RadixClassGroups RadixBackendRelocate RadixRAMBuild.
Import ListNotations.
Set Implicit Arguments.
Local Arguments at_site {ts p v} _.
Set Universe Polymorphism.
Lemma position_read f rs ts p v:cap f ts->In(v,p)(RadixSpanBank.sites 0 ts)->
 RadixRAMTrie.read(digits f p)(RadixPositionTable.position_db f rs ts)=Some(RadixPositionTable.tag(RadixArgumentSites.flag v),RadixClassGroups.name f rs v,digits f(p+ClosedTarget.size v)).
Proof. intros Cap At;apply(@RadixPositionTable.lookup _ f RadixRAMTrie.Empty(RadixPositionTable.at_pos f rs(v,p)));[apply RadixPositionTable.site_width|apply RadixPositionTable.sites_distinct;unfold cap in Cap;change(length(RadixInternBank.source ts)<2^f);lia|constructor|apply in_map,At]. Qed.
Lemma store_read f ts t p v:safe f ts->cap f ts->RadixRAMBuild.registered f(RadixOrdinaryRecords.bank f ts)t->In(v,p)(RadixSpanBank.sites 0 ts)->
 RadixRAMTrie.read(digits f p)t=Some(RadixOrdinaryRecords.entry f(v,p)).
Proof. intros Safe Cap [Fit Look] At;rewrite Look by apply digits_length;rewrite digits_number by(pose proof(@row_bound f ts p v Safe Cap At);lia);unfold RadixOrdinaryRecords.bank;rewrite nth_error_map,(at_site At);reflexivity. Qed.
Lemma agreed f t rs ts ids p q x y:RadixInternKeys.valid f t rs->RadixOrdinaryLookup.faithful ts f rs ids->RadixOrdinaryLookup.exact_names ts ids->
 In(x,p)(RadixSpanBank.sites 0 ts)->In(y,q)(RadixSpanBank.sites 0 ts)->(RadixClassGroups.name f rs x=RadixClassGroups.name f rs y<->x=y).
Proof. intros Valid All Exact X Y;pose proof(at_site X)as PX;pose proof(at_site Y)as QY;
 destruct(@RadixOrdinaryLookup.indexed f t rs ts ids p x Valid All PX)as[Ix _];destruct(@RadixOrdinaryLookup.indexed f t rs ts ids q y Valid All QY)as[Iy _];exact(Exact _ _ _ _ _ _ _ _ PX QY Ix Iy). Qed.
Lemma class_width f t rs ts ids p x:RadixInternKeys.valid f t rs->RadixOrdinaryLookup.faithful ts f rs ids->In(x,p)(RadixSpanBank.sites 0 ts)->length(RadixClassGroups.name f rs x)=f.
Proof. intros Valid All X;destruct(@RadixOrdinaryLookup.indexed f t rs ts ids p x Valid All(at_site X))as[_[_[_ H]]];exact H. Qed.
Definition tag v:=RadixBackendRelocate.tag_id(RadixOrdinaryRecords.kind(RadixOrdinaryRecords.token v)).
Lemma pi_test v:pi(tag v)=match v with ClosedTarget.node prod_tag _ _=>true|_=>false end.
Proof. destruct v;try destruct o;reflexivity. Qed.
Lemma next_index f p:S p<2^f->plusbit(digits f p)true=digits f(S p).
Proof. intro Fit;apply RadixRAMTrie.digits_unique;[rewrite plusbit_length,!digits_length;reflexivity|rewrite plusbit_value by(rewrite digits_length,digits_number by lia;cbn[Nat.b2n];lia);rewrite !digits_number by lia;cbn[Nat.b2n];lia]. Qed.
Theorem compare_product {U:Set} f synth t rs ts ids orig i j p a b v(o:term label U):let slots:=RadixPositionTable.position_db f rs ts in let k:=RadixClassGroups.name f rs in
 safe f ts->cap f ts->RadixRAMBuild.registered f(RadixOrdinaryRecords.bank f ts)synth->RadixInternKeys.valid f t rs->RadixOrdinaryLookup.faithful ts f rs ids->RadixOrdinaryLookup.exact_names ts ids->
 In(a,i)(RadixSpanBank.sites 0 ts)->In(b,j)(RadixSpanBank.sites 0 ts)->In(v,p)(RadixSpanBank.sites 0 ts)->
 exists bit d,RadixBackendWire.path pos table(input(k a)(k b)(digits f p)synth orig slots o)d d(out bit(store synth)(store orig)(store slots)o)/\
 (bit=true<->ClosedTarget.node prod_tag a b=v) /\ d<=39*f+54.
Proof. intros slots k Safe Cap Reg Valid All Exact A B V;
 pose proof(@store_read f ts synth p v Safe Cap Reg V)as Read;pose proof(@class_width f t rs ts ids i a Valid All A)as Wa;pose proof(@class_width f t rs ts ids j b Valid All B)as Wb;
 set(arg:=digits f(RadixOrdinaryRecords.payload(RadixOrdinaryRecords.token v)));set(edge:=digits f(p+ClosedTarget.size v));
 change(RadixRAMTrie.read(digits f p)synth=Some(tag v,arg,edge))in Read;
 assert(Miss:pi(tag v)=false->exists bit d,RadixBackendWire.path pos table(input(k a)(k b)(digits f p)synth orig slots o)d d(out bit(store synth)(store orig)(store slots)o) /\(bit=true<->ClosedTarget.node prod_tag a b=v) /\ d<=39*f+54).
 { intro No;destruct(@nonproduct U f synth orig slots(k a)(k b)(digits f p)(tag v)arg edge o(proj1 Reg)(digits_length _ _)(digits_length _ _)(digits_length _ _)Wa Wb Read No)as[d[P C]];exists false,d;split;[exact P|];split;[split;[discriminate|intro E;subst v;rewrite pi_test in No;discriminate]|lia]. }
 destruct v as[n|n|n|op l r];try (apply Miss;apply pi_test);destruct op;try (apply Miss;apply pi_test);
 destruct(@forest_children ts p prod_tag l r V)as[L R];
 pose proof(@position_read f rs ts(S p)l Cap L)as PL;pose proof(@position_read f rs ts(S p+ClosedTarget.size l)r Cap R)as PR;
 pose proof(@class_width f t rs ts ids (S p)l Valid All L)as Wl;pose proof(@class_width f t rs ts ids(S p+ClosedTarget.size l)r Valid All R)as Wr;
 assert(WS:RadixRAMTrie.fits f slots)by(apply RadixPositionTable.fill_keeps;[apply RadixPositionTable.site_width|constructor]);
 assert(Next:digits f(S p)=plusbit(digits f p)true)by(symmetry;apply next_index;pose proof(@row_bound f ts(S p)l Safe Cap L);lia);
 destruct(@product U f synth orig slots(k a)(k b)(digits f p)(tag(ClosedTarget.node prod_tag l r))arg edge(digits f(S p))(k l)(digits f(S p+ClosedTarget.size l))(k r)(digits f(S p+ClosedTarget.size l+ClosedTarget.size r))(RadixPositionTable.tag(RadixArgumentSites.flag l))(RadixPositionTable.tag(RadixArgumentSites.flag r))o(proj1 Reg)WS(digits_length _ _)(digits_length _ _)(digits_length _ _)Wa Wb Wl(digits_length _ _)Wr(digits_length _ _)Read eq_refl Next PL PR)as[d[P[Law C]]];
 eexists _,d;split;[exact P|];split;[rewrite Law;unfold k;rewrite (@agreed f t rs ts ids (S p)i l a Valid All Exact L A),(@agreed f t rs ts ids(S p+ClosedTarget.size l)j r b Valid All Exact R B);intuition congruence|exact C]. Qed.
Print Assumptions compare_product.
