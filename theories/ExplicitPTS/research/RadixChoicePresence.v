From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetVector PRAMNames Intervals ClosedTarget.
From PTSrk.ExplicitPTS.research Require RadixChoiceGeometry RadixResolveWords RadixChoiceApplication.
Import ListNotations.
Set Implicit Arguments.
Definition empty:RadixChoiceIndex.databases:=(RadixRAMTrie.Empty,RadixRAMTrie.Empty).
Definition db f xs:=RadixChoiceBuild.index f 0 0 empty xs.
Definition before(xs:list RadixChoiceBuild.bundle) i:=RadixChoiceBuild.mass(firstn i xs).
Lemma empty_valid f:RadixChoiceIndex.valid f empty.
Proof. split;apply RadixChoiceIndex.blank_db. Qed.
Lemma found key ks : forall n,RadixCatalogChoice.find_key key ks=Some n->nth_error ks n=Some key.
Proof. induction ks as[|a ks IH];intros n;cbn[RadixCatalogChoice.find_key];[discriminate|].
 destruct(RadixCatalogChoice.key_eq key a)as[<-|D];[intros H;injection H as <-;reflexivity|].
 destruct(RadixCatalogChoice.find_key key ks)as[r|]eqn:R;try discriminate;intros H;injection H as <-;apply IH;reflexivity. Qed.
Lemma missing key ks:RadixCatalogChoice.find_key key ks=None <-> ~In key ks.
Proof. induction ks as[|a ks IH];cbn[RadixCatalogChoice.find_key In];[tauto|].
 destruct(RadixCatalogChoice.key_eq key a)as[->|D];[intuition discriminate|].
 destruct(RadixCatalogChoice.find_key key ks);cbn[option_map]in *;intuition congruence. Qed.
Lemma fetch f xs i p e rs:Forall(RadixChoiceBuild.width_ok f)xs->Forall(fun b=>NoDup(map fst(snd b)))xs->length xs<2^f->
 nth_error xs i=Some(p,e,rs)->forall t k n,nth_error rs t=Some(k,n)->
 RadixChoiceReadback.get f i k(db f xs)=Some(RadixChoiceIndex.cell f(before xs i+t)n).
Proof. intros W K I A t k n R;exact(@RadixChoiceReadback.index_at f xs W K 0 0 empty i p e rs(empty_valid _)I A t k n R). Qed.
Lemma unlisted f xs i p e rs k:Forall(RadixChoiceBuild.width_ok f)xs->length xs<2^f->length k=f->
 nth_error xs i=Some(p,e,rs)->~In(Some k)(map fst rs)->RadixChoiceReadback.get f i(Some k)(db f xs)=None.
Proof. intros W I Q A N;pose proof(@RadixChoiceReadback.index_absent f xs W 0 0 empty i p e rs(Some k)(empty_valid _)I Q A N)as Exact;cbn[Nat.add]in Exact;unfold db;rewrite Exact;
 apply RadixRAMTrie.empty_read. Qed.
Lemma row_at {K V}(ks:list(K*V)) n k:nth_error(map fst ks)n=Some k->exists v,nth_error ks n=Some(k,v).
Proof. rewrite nth_error_map;destruct(nth_error ks n)as[[x y]|]eqn:R;try discriminate;intros E;injection E as <-;now exists y. Qed.

Theorem pick_at f xs i p e rs ks k:Forall(RadixChoiceBuild.width_ok f)xs->Forall(fun b=>NoDup(map fst(snd b)))xs->
 length xs<2^f->nth_error xs i=Some(p,e,rs)->map fst rs=None::map (@Some(list bool))ks->length k=f->
 let store:=db f xs in exists pick,
 RadixResolveWords.denotes f(fst store)(snd store)i k pick /\
 (RadixResolveWords.hit pick=true <->In k ks) /\
 fst(RadixResolveWords.value pick)=before xs i+RadixCatalogChoice.offset k ks /\
 nth_error(map snd rs)(RadixCatalogChoice.offset k ks)=Some(snd(RadixResolveWords.value pick)).
Proof. intros W K I A Keys Q store;assert(First:nth_error(map fst rs)0=Some None)by(now rewrite Keys).
 destruct(@row_at _ _ rs 0 None First)as[n0 N];pose proof(@fetch f xs i p e rs W K I A 0 None n0 N)as Base;rewrite Nat.add_0_r in Base.
 unfold RadixCatalogChoice.offset;destruct(RadixCatalogChoice.find_key k ks)as[t|]eqn:R.
 - pose proof(@found k ks t R)as At;assert(Key:nth_error(map fst rs)(S t)=Some(Some k))by(rewrite Keys;cbn[nth_error];now rewrite nth_error_map,At).
   destruct(@row_at _ _ rs(S t)(Some k)Key)as[n B];pose proof(@fetch f xs i p e rs W K I A(S t)(Some k)n B)as Group.
   exists(RadixResolveWords.Pick(before xs i,n0)(Some(before xs i+S t,n)));split;[repeat split;assumption|].
   cbn[RadixResolveWords.hit RadixResolveWords.value RadixResolveWords.group fst snd];split;[split;[intro;now apply nth_error_In in At|reflexivity]|split;[reflexivity|now rewrite nth_error_map,B]].
 - apply missing in R;assert(No:~In(Some k)(map fst rs)).
   { rewrite Keys;intros[D|D];[discriminate|apply in_map_iff in D as[x[H X]];injection H as ->;contradiction]. }
   pose proof(@unlisted f xs i p e rs k W I Q A No)as Group;exists(RadixResolveWords.Pick(before xs i,n0)None);split;[repeat split;assumption|].
   cbn[RadixResolveWords.hit RadixResolveWords.value RadixResolveWords.group RadixResolveWords.default fst snd];rewrite Nat.add_0_r;split;[intuition discriminate|split;[reflexivity|now rewrite nth_error_map,N]]. Qed.

Definition full f rr ts:=RadixChoiceSource.records f rr(RadixCatalog.operands_size ts)(RadixCatalog.located 0 ts).
Definition lookup f rr ts:=db f(full f rr ts).
Lemma sizes f rr ts:length(full f rr ts)=length ts.
Proof. unfold full,RadixChoiceSource.records;rewrite length_map;generalize 0 as p;induction ts;intros;cbn;auto. Qed.
Theorem operand f m rr ts cap i t p key value:RadixInternKeys.valid f m rr->
 Forall(RadixForestCatalog.admissible f rr cap)(RadixCatalog.located 0 ts)->length(full f rr ts)<2^f->
 nth_error(RadixCatalog.located 0 ts)i=Some(t,p)->RadixChoiceGeometry.shown f rr value->RadixChoiceGeometry.safe f value->
 key=RadixClassGroups.name f rr value->let ds:=lookup f rr ts in exists pick,
 RadixResolveWords.denotes f(fst ds)(snd ds)i key pick /\
 (RadixResolveWords.hit pick=true <-> In value(RadixInternBank.roots t)) /\
 fst(RadixResolveWords.value pick)=before(full f rr ts)i+RadixCatalog.chosen value(RadixChoiceGeometry.groups t p) /\
 nth_error(map SparseViewNames.extent(RadixCatalog.bundle(RadixCatalog.operands_size ts)(t,p)))
 (RadixCatalog.chosen value(RadixChoiceGeometry.groups t p))=Some(snd(RadixResolveWords.value pick)).
Proof. intros V A I Loc X XS -> ds;set(pin:=RadixCatalog.operands_size ts)in *;set(rs:=RadixForestRun.directory_contents f rr t p pin);
 set(ks:=RadixChoiceGeometry.keys f rr t p);set(xs:=full f rr ts)in *.
 destruct(@RadixChoiceGeometry.table_valid f m rr pin cap (RadixCatalog.located 0 ts)V A)as[Widths Uniq].
 assert(At:nth_error xs i=Some(p,p+size t,rs))by(unfold xs,full,RadixChoiceSource.records;rewrite nth_error_map,Loc;reflexivity).
 assert(Adm:=proj1(Forall_forall _ _)A _ (nth_error_In _ _ Loc)).
 destruct(RadixCatalogChoice.fields f rr t p pin)as[Keys Lens];fold rs in Keys,Lens.
 assert(K:map fst rs=None::map (@Some(list bool))ks)by(rewrite Keys;unfold ks,RadixChoiceGeometry.keys;rewrite map_map;reflexivity).
 set(name:=RadixClassGroups.name f rr);assert(W:length(name value)=f)by(eapply RadixInternTree.id_length;eassumption).
 destruct(@pick_at f xs i p(p+size t)rs ks(name value)Widths Uniq I At K W)as[u[D[Member[Id N]]]].
 assert(F:forall a,In a(RadixGroupOrder.keys(RadixChoiceGeometry.groups t p))->(name a=name value<->a=value)).
 { intros a InA;destruct(@RadixChoiceGeometry.class_info f rr cap t p Adm a InA)as[Y YS];exact(@RadixChoiceGeometry.faithful f m rr a value V Y X YS XS). }
 assert(C:RadixCatalogChoice.offset(name value)ks=RadixCatalog.chosen value(RadixChoiceGeometry.groups t p)).
 { apply RadixCatalogChoice.class_choice;intros g InG;apply F,in_map,InG. }
 exists u;split;[exact D|];split.
 - rewrite Member;unfold ks;rewrite RadixChoiceGeometry.encoded,<-(@RadixChoiceGeometry.in_group t p value);split.
   + intros M;apply in_map_iff in M as[a[E InA]];apply(F a InA)in E;now subst a.
   + apply in_map.
 - rewrite C in Id,N;split;[exact Id|rewrite <-Lens;exact N]. Qed.
Print Assumptions operand.
