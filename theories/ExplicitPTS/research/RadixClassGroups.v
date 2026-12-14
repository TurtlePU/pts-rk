From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetVector ClosedTarget RAMPortGraph.
From PTSrk.ExplicitPTS.research Require RadixGroupRelease RadixGroupCollect RadixGroupOrder RadixCatalog RadixSpanBank RadixInternKeys RadixInternTree.
Import ListNotations.
Set Implicit Arguments.
Module C:=RadixGroupCollect.
Module R:=RadixGroupRelease.
Module B:=RadixSpanBank.
Module I:=RadixInternKeys.
Definition trees:=list(ClosedTarget.tree*nat).
Definition faithful (id:ClosedTarget.tree->C.bits)(xs:list ClosedTarget.tree):=forall x y,In x xs->In y xs->id x=id y->x=y.
Lemma member id xs x:faithful id(x::xs)->(In (id x)(map id xs)<-> In x xs).
Proof. intro F;split;[intro InX;apply in_map_iff in InX as[y[E Y]];assert(y=x)by(apply F;cbn;auto);now subst|apply in_map]. Qed.
Lemma nodups id xs:faithful id xs->nodup C.eqs(map id xs)=map id(nodup tree_eq xs).
Proof. induction xs as[|a xs IH];[reflexivity|];intro F;cbn[map nodup];
 assert(K:faithful id xs)by(intros x y X Y E;apply F;cbn;auto);rewrite(IH K);pose proof(member F)as M;
 destruct(in_dec C.eqs (id a)(map id xs)),(in_dec tree_eq a xs);cbn[map];try reflexivity;tauto. Qed.
Definition row f id(z:ClosedTarget.tree*nat):C.record:=(id(fst z),B.interval_at f z).
Definition interval f x p:=(digits f p,digits f(p+ClosedTarget.size x)).
Definition group f(id:ClosedTarget.tree->C.bits)(z:ClosedTarget.tree*list nat):=(id(fst z),map(interval f(fst z))(snd z)).
Lemma hits f id x (rs:trees):(forall y,In y(map (@fst ClosedTarget.tree nat)rs)->id x=id y->x=y)->
 C.matches(id x)(map(row f id)rs)=map(interval f x)(RadixGroupOrder.addresses x rs).
Proof. induction rs as[|[y p]rs IH];intro F;[reflexivity|].
 assert(K:forall z,In z(map (@fst ClosedTarget.tree nat)rs)->id x=id z->x=z)by(intros;apply F;cbn;auto).
 unfold C.matches at 1;unfold RadixGroupOrder.addresses at 1;cbn [map filter row fst snd].
 destruct(C.eqs(id x)(id y))as[E|N],(tree_eq x y)as[<-|D];try contradiction;try congruence.
 - change(interval f x p::C.matches(id x)(map(row f id)rs)=interval f x p::map(interval f x)(RadixGroupOrder.addresses x rs));now rewrite IH.
 - exfalso;apply D,F;[now left|assumption].
 - exact(IH K).
Qed.
Theorem canonical f id(rs:trees):faithful id(map (@fst ClosedTarget.tree nat)rs)->
 R.canonical(map(row f id)rs)=map(group f id)(RadixCatalog.group_roots rs).
Proof. intro F;unfold R.canonical;rewrite <-RadixGroupOrder.exact_groups;unfold RadixGroupOrder.group_by_last.
 assert(Keys:map(@fst C.bits C.interval)(map(row f id)rs)=map id(map (@fst ClosedTarget.tree nat)rs)).
 { rewrite !map_map;reflexivity. }
 rewrite Keys,nodups by assumption;rewrite <-map_rev,!map_map;apply map_ext_in;intros x X;rewrite <-in_rev,nodup_In in X;
 unfold group;cbn [fst snd];f_equal;apply hits;intros y Y E;apply F;assumption.
Qed.
Fixpoint syntax_eq(x y:I.syntax):{x=y}+{x<>y}.
Proof. decide equality;apply C.eqs. Defined.
Definition name f (rs:list I.row)t:=match find(fun r=>if syntax_eq(I.source r)(I.encode f t)then true else false)rs with Some r=>I.name r|None=>[]end.
Lemma name_exact f m rs t i:I.valid f m rs->I.has rs(I.encode f t)i->name f rs t=i.
Proof. intros Good H;unfold name;destruct(find _ rs)as[r|]eqn:E.
 - apply find_some in E as[InR Ok];destruct(syntax_eq (I.source r)(I.encode f t));[|discriminate].
   assert(K:I.has rs(I.encode f t)(I.name r))by(exists r;auto).
   apply(proj1(I.unique Good K H));reflexivity.
 - destruct H as[r[N [S0 Value]]];pose proof(find_none _ _ E _ N)as No;change((if syntax_eq(I.source r)(I.encode f t)then true else false)=false)in No;rewrite S0 in No;destruct(syntax_eq (I.encode f t)(I.encode f t));congruence.
Qed.
Definition aligned f rs(z:ClosedTarget.tree*nat)i:=I.has rs(I.encode f(fst z))i.
Lemma names_list f m rs(sites:trees)ids:I.valid f m rs->Forall2(aligned f rs)sites ids->ids=map(fun z=>name f rs(fst z))sites.
Proof. intros Good;induction 1;cbn[map];[reflexivity|rewrite IHForall2;f_equal;symmetry;eapply name_exact;eassumption]. Qed.
Theorem named_groups {A:Set} f m rs sites ids(o:term C.label A):I.valid f m rs->Forall2(aligned f rs)sites ids->
 Forall(fun z=>Forall(fun t=>PRAMNames.token_word t<2^f)(Intervals.prefix(fst z)))sites->
 exists d,C.W.path C.pos C.table(R.start(combine ids(map(B.interval_at f)sites))o)d d
 (R.released(map(group f(name f rs))(RadixCatalog.group_roots sites))o) /\ d<=(15*f+20)*length sites+6.
Proof. intros Good Align Safe;set(id:=name f rs).
 assert(Names:forall x,In x(map (@fst ClosedTarget.tree nat)sites)->I.has rs(I.encode f x)(id x)).
 { clear Safe;intros x H;apply in_map_iff in H as[z[<- Z]];induction Align as[|v i vs is H0 All IH];[contradiction|].
   destruct Z as[<-|Z];[unfold id;rewrite(@name_exact f m rs (fst v) i Good H0);exact H0|apply IH;assumption]. }
 assert(F:faithful id(map (@fst ClosedTarget.tree nat)sites)).
 { intros x y X Y E;pose proof(proj2(I.unique Good(Names x X)(Names y Y))E)as Z.
   apply in_map_iff in X as[xs[<- HX]];apply in_map_iff in Y as[ys[<- HY]].
   exact(proj1(@I.encoding_exact f (fst xs)(fst ys)(proj1(Forall_forall _ _)Safe _ HX)(proj1(Forall_forall _ _)Safe _ HY))Z). }
 assert(Width:Forall(fun z:C.record=>length(fst z)=f)(map(row f id)sites)).
 { apply Forall_map,Forall_forall;intros z Z;eapply RadixInternTree.id_length;[exact Good|apply Names,in_map,Z]. }
 assert(Inputs:combine ids(map(B.interval_at f)sites)=map(row f id)sites).
 { rewrite(@names_list f m rs sites ids Good Align);fold id;clear -id f;induction sites as[|a xs IH];[reflexivity|cbn[map combine];now rewrite IH]. }
 rewrite Inputs,<-canonical by exact F.
 destruct(@R.all_groups A f (map(row f id)sites)o Width)as[d[P Bound]];exists d;split;[exact P|now rewrite length_map in Bound]. 
Qed.
Print Assumptions named_groups.
