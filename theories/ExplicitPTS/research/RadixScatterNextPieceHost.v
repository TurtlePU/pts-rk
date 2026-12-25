From PTSrk.ExplicitPTS.research Require RadixScatterNextParallel.
From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortRuleIntegrity.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts RadixSortedRead
 RadixLookup RadixScatter RadixScatterPair RadixReplyTraversal RadixOpenPorts.
From PTSrk.ExplicitPTS.research Require RadixReplyPorts RadixLevelHost RadixScatterNextAffinePorts RadixGatherPairHost RadixScatterNextPiecePairs.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive symbol:Set:=Core(s:RadixLevelHost.symbol)|Piece(c:RadixScatterNextAffinePorts.cmd)|Bundle(c:RadixScatterNextPiecePairs.cmd)|ToBundle|OpenOutput.
Definition sort s:=Core(RadixLevelHost.sort s).
Definition gather s:=Core(RadixLevelHost.gather s).
Definition alu s:=match s with RadixScatterNextAffinePorts.Sort a=>sort a|RadixScatterNextAffinePorts.Cmd c=>Piece c end.
Definition decode s:=match s with Core(RadixLevelHost.Adj a)=>option_map RadixScatterNextAffinePorts.Sort(RadixLevelHost.as_sort a)
 |Piece c=>Some(RadixScatterNextAffinePorts.Cmd c)|_=>None end.
Definition bundle s:=match s with RadixScatterNextPiecePairs.Sort a=>sort a|RadixScatterNextPiecePairs.Cmd c=>Bundle c end.
Definition decode_pair s:=match s with Core(RadixLevelHost.Adj a)=>option_map RadixScatterNextPiecePairs.Sort(RadixLevelHost.as_sort a)
 |Bundle c=>Some(RadixScatterNextPiecePairs.Cmd c)|_=>None end.
Definition positive s:=match s with Core a=>RadixLevelHost.positive a|Piece c=>RadixScatterNextAffinePorts.positive(RadixScatterNextAffinePorts.Cmd c)|Bundle c=>RadixScatterNextPiecePairs.positive(RadixScatterNextPiecePairs.Cmd c)|_=>false end.
Definition arity s:=match s with Core a=>RadixLevelHost.arity a|Piece c=>RadixScatterNextAffinePorts.aux(RadixScatterNextAffinePorts.Cmd c)|Bundle c=>RadixScatterNextPiecePairs.arity(RadixScatterNextPiecePairs.Cmd c)|ToBundle=>2|OpenOutput=>1 end.
Definition pair_rule p n:=match decode_pair p,decode_pair n with Some a,Some b=>option_map(place bundle)(RadixScatterNextPiecePairs.table a b)|_,_=>None end.
Definition alu_rule p n:=match decode p,decode n with Some a,Some b=>option_map(place alu)(RadixScatterNextAffinePorts.table a b)|_,_=>None end.
Definition table p n:option(graph symbol nat):=match n with
 |ToBundle=>match p with Piece RadixScatterNextAffinePorts.Done=>Some(equation(var 0)(node(Bundle RadixScatterNextPiecePairs.Begin)[var 1;var 2]))|_=>None end
 |OpenOutput=>match p with Bundle RadixScatterNextPiecePairs.Done=>Some(equation(var 0)(var 1))|_=>None end
 |Piece _=>alu_rule p n|Bundle _=>pair_rule p n
 |Core b=>match p with Core a=>option_map(place Core)(RadixLevelHost.table a b)|Piece _=>alu_rule p n|Bundle _=>pair_rule p n|_=>None end end.
Lemma decode_alu s:decode(alu s)=Some s.
Proof. destruct s;[cbn [alu sort decode RadixLevelHost.sort];now rewrite RadixLevelHost.sort_decodes|reflexivity]. Qed.
Lemma alu_decode s x:decode s=Some x->alu x=s.
Proof. destruct s as [a|c|c| | ];try discriminate;[destruct a;try discriminate|intro E;inversion E;reflexivity].
 cbn [decode];match goal with |- context[RadixLevelHost.as_sort ?a]=>destruct(RadixLevelHost.as_sort a)eqn:Q end;try discriminate;intro E;inversion E;unfold alu,sort,RadixLevelHost.sort;now rewrite(RadixLevelHost.sort_faithful _ Q).
Qed.
Lemma alu_pol s:positive(alu s)=RadixScatterNextAffinePorts.positive s.
Proof. destruct s;[apply (RadixLevelHost.gather_positive(RadixReplyPorts.Sort s))|reflexivity]. Qed.
Lemma alu_arity s:arity(alu s)=RadixScatterNextAffinePorts.aux s.
Proof. destruct s;[apply RadixLevelHost.sort_arity|reflexivity]. Qed.
Lemma decode_bundle s:decode_pair(bundle s)=Some s.
Proof. destruct s;[cbn [bundle sort decode_pair RadixLevelHost.sort];now rewrite RadixLevelHost.sort_decodes|reflexivity]. Qed.
Lemma bundle_decode s x:decode_pair s=Some x->bundle x=s.
Proof. destruct s as [a|c|c| | ];try discriminate;[destruct a;try discriminate|intro E;inversion E;reflexivity].
 cbn [decode_pair];match goal with |- context[RadixLevelHost.as_sort ?a]=>destruct(RadixLevelHost.as_sort a)eqn:Q end;try discriminate;intro E;inversion E;unfold bundle,sort,RadixLevelHost.sort;now rewrite(RadixLevelHost.sort_faithful _ Q).
Qed.
Lemma bundle_pol s:positive(bundle s)=RadixScatterNextPiecePairs.positive s.
Proof. destruct s;[apply (RadixLevelHost.gather_positive(RadixReplyPorts.Sort s))|reflexivity]. Qed.
Lemma bundle_arity s:arity(bundle s)=RadixScatterNextPiecePairs.arity s.
Proof. destruct s;[apply RadixLevelHost.sort_arity|reflexivity]. Qed.
Lemma compose_term {S T U A:Set}(i:S->T)(j:T->U)(x:term S A):rename j(rename i x)=rename(fun a=>j(i a))x.
Proof. revert x;fix IH 1;intros [a|s args];[reflexivity|];cbn [rename];rewrite map_map;f_equal;induction args;cbn [map];congruence. Qed.
Lemma compose_graph {S T U A:Set}(i:S->T)(j:T->U)(g:graph S A):place j(place i g)=place(fun a=>j(i a))g.
Proof. induction g;cbn [place];rewrite ?compose_term,?IHg,?IHg1,?IHg2;reflexivity. Qed.
Lemma gather_pol s:positive(gather s)=RadixReplyPorts.positive s. Proof. apply RadixLevelHost.gather_positive. Qed.
Lemma gather_table p n:table(gather p)(gather n)=option_map(place gather)(RadixReplyPorts.table p n).
Proof. unfold gather;cbn [table];rewrite RadixLevelHost.gather_table;destruct(RadixReplyPorts.table p n);[cbn [option_map];now rewrite compose_graph|reflexivity]. Qed.
Lemma sort_pol s:positive(sort s)=RadixPorts.positive s. Proof. apply (gather_pol(RadixReplyPorts.Sort s)). Qed.
Lemma sort_table a b:table(sort a)(sort b)=option_map(place sort)(RadixPorts.table a b).
Proof. apply(@RadixGatherPairHost.sort_table symbol gather table gather_table). Qed.
Lemma sort_source p n: RadixScatterNextAffinePorts.table(RadixScatterNextAffinePorts.Sort p)(RadixScatterNextAffinePorts.Sort n)=option_map(place RadixScatterNextAffinePorts.Sort)(RadixPorts.table p n). Proof. destruct p;reflexivity. Qed.
Lemma alu_table p n:table(alu p)(alu n)=option_map(place alu)(RadixScatterNextAffinePorts.table p n).
Proof. destruct p as [p|p],n as [n|n].
 - rewrite sort_source;fold(sort p);fold(sort n). change(alu(RadixScatterNextAffinePorts.Sort p))with(sort p);change(alu(RadixScatterNextAffinePorts.Sort n))with(sort n).
   rewrite sort_table;destruct(RadixPorts.table p n);[cbn [option_map];now rewrite compose_graph|reflexivity].
 - change(match decode(alu(RadixScatterNextAffinePorts.Sort p)) with Some a=>option_map(place alu)(RadixScatterNextAffinePorts.table a(RadixScatterNextAffinePorts.Cmd n))|None=>None end=option_map(place alu)(RadixScatterNextAffinePorts.table(RadixScatterNextAffinePorts.Sort p)(RadixScatterNextAffinePorts.Cmd n)));now rewrite decode_alu.
 - change(match decode(alu(RadixScatterNextAffinePorts.Sort n)) with Some a=>option_map(place alu)(RadixScatterNextAffinePorts.table(RadixScatterNextAffinePorts.Cmd p)a)|None=>None end=option_map(place alu)(RadixScatterNextAffinePorts.table(RadixScatterNextAffinePorts.Cmd p)(RadixScatterNextAffinePorts.Sort n)));now rewrite decode_alu.
 - reflexivity.
Qed.
Lemma bundle_source p n: RadixScatterNextPiecePairs.table(RadixScatterNextPiecePairs.Sort p)(RadixScatterNextPiecePairs.Sort n)=option_map(place RadixScatterNextPiecePairs.Sort)(RadixPorts.table p n). Proof. destruct p;reflexivity. Qed.
Lemma bundle_table p n:table(bundle p)(bundle n)=option_map(place bundle)(RadixScatterNextPiecePairs.table p n).
Proof. destruct p as [p|p],n as [n|n].
 - rewrite bundle_source;fold(sort p);fold(sort n). change(bundle(RadixScatterNextPiecePairs.Sort p))with(sort p);change(bundle(RadixScatterNextPiecePairs.Sort n))with(sort n).
   rewrite sort_table;destruct(RadixPorts.table p n);[cbn [option_map];now rewrite compose_graph|reflexivity].
 - change(match decode_pair(bundle(RadixScatterNextPiecePairs.Sort p)) with Some a=>option_map(place bundle)(RadixScatterNextPiecePairs.table a(RadixScatterNextPiecePairs.Cmd n))|None=>None end=option_map(place bundle)(RadixScatterNextPiecePairs.table(RadixScatterNextPiecePairs.Sort p)(RadixScatterNextPiecePairs.Cmd n)));now rewrite decode_bundle.
 - change(match decode_pair(bundle(RadixScatterNextPiecePairs.Sort n)) with Some a=>option_map(place bundle)(RadixScatterNextPiecePairs.table(RadixScatterNextPiecePairs.Cmd p)a)|None=>None end=option_map(place bundle)(RadixScatterNextPiecePairs.table(RadixScatterNextPiecePairs.Cmd p)(RadixScatterNextPiecePairs.Sort n)));now rewrite decode_bundle.
 - reflexivity.
Qed.
Definition good p n rhs:=intact positive arity p n rhs /\ size rhs<=7.
Lemma copied_good {X:Set}(i:X->symbol)(pol:X->bool)(ar:X->nat)(src:X->X->option(graph@{Set Set Set Set} X nat))bound
 (P:forall s,positive(i s)=pol s)(N:forall s,arity(i s)=ar s)(Sig:rules_well_formed pol ar src bound):
 bound<=7->forall x y g,option_map(place i)(src x y)=Some g->good(i x)(i y)g.
Proof. intros B x y g E;split;[eapply inherit;eauto|];destruct(src x y)as [z|]eqn:R;try discriminate;inversion E;rewrite regraph_size;destruct(Sig _ _ _ R)as(_&_&_&_&_&Z);lia. Qed.
Lemma paired_side x y g:match decode_pair x,decode_pair y with Some a,Some b=>option_map(place bundle)(RadixScatterNextPiecePairs.table a b)|_,_=>None end=Some g->good x y g.
Proof. destruct(decode_pair x)eqn:X,(decode_pair y)eqn:Y;try discriminate;intros E;rewrite <-(bundle_decode _ X),<-(bundle_decode _ Y);exact(@copied_good _ bundle _ _ _ _ bundle_pol bundle_arity RadixScatterNextPiecePairs.signature ltac:(lia) _ _ _ E). Qed.
Lemma affine_side x y g:match decode x,decode y with Some a,Some b=>option_map(place alu)(RadixScatterNextAffinePorts.table a b)|_,_=>None end=Some g->good x y g.
Proof. destruct(decode x)eqn:X,(decode y)eqn:Y;try discriminate;intros E;rewrite <-(alu_decode _ X),<-(alu_decode _ Y);exact(@copied_good _ alu _ _ _ _ alu_pol alu_arity RadixScatterNextAffinePorts.signature ltac:(lia) _ _ _ E). Qed.
Theorem signature:rules_well_formed positive arity table 7.
Proof. intros x y g H;assert(G:good x y g).
 { destruct x as [x|x|x| | ],y as [y|y|y| | ];try (apply affine_side;exact H);try(apply paired_side;exact H);try discriminate.
   - eapply (@copied_good _ Core _ _ _ _ (fun _=>eq_refl)(fun _=>eq_refl)RadixLevelHost.signature);[lia|exact H].
   - destruct x;try discriminate;inversion H;subst;unfold good,intact;repeat split;try reflexivity;cbn;auto;try lia;try apply Permutation_refl.
   - destruct x;try discriminate;inversion H;subst;unfold good,intact;repeat split;try reflexivity;cbn;auto;try lia;try apply Permutation_refl. }
 unfold good,intact in G;tauto.
Qed.
Print Assumptions signature.

Definition obj {A:Set} x:term symbol A:=material(RadixOpenPorts.lit alu x).
Lemma word_sort {A:Set} bs:@obj A(RadixScatterNextAffinePorts.word bs)=rename sort(RadixPorts.bits bs).
Proof. induction bs;unfold obj in *;cbn [RadixScatterNextAffinePorts.word RadixPorts.bits lit material rename map];rewrite ?IHbs;reflexivity. Qed.
Lemma raw_sort {A:Set} t:@obj A(RadixScatterNextAffinePorts.raw t)=rename sort(RadixPorts.tree(rmap(fun x=>idle(RadixScatterNextAffinePorts.payload x))t)).
Proof. pose proof(@word_sort A)as E;unfold obj in E;induction t;unfold obj in *;
 cbn [RadixScatterNextAffinePorts.raw rmap idle RadixPorts.tree RadixPorts.fork_term lit material map rename];rewrite ?E,?IHt1,?IHt2;reflexivity. Qed.
Lemma restored_sort {A:Set} t:@obj A(RadixScatterNextAffinePorts.restored t)=rename sort(RadixPorts.tree(rmap idle t)).
Proof. pose proof(@word_sort A)as E;unfold obj in E;induction t;unfold obj in *;
 cbn [RadixScatterNextAffinePorts.restored rmap idle RadixPorts.tree RadixPorts.fork_term lit material map rename];rewrite ?E,?IHt1,?IHt2;reflexivity. Qed.
Definition resume {A:Set} t(o:term symbol A):=node(Piece RadixScatterNextAffinePorts.Begin)[obj(RadixScatterNextAffinePorts.directory t);o].
Definition resolved {A:Set} t(o:term symbol A):=equation(node(Piece RadixScatterNextAffinePorts.Done)[rename sort(RadixPorts.tree(rmap idle t))])o.
Theorem guarded_resolve_bank {A:Set} f t(o:term symbol A):Forall(RadixScatterNextAffinePorts.fits f)(seq_of t)->
 exists d w,RadixScatterNextParallel.trail positive table
  (scatter_end sort (Some(rmap(fun x=>idle(RadixScatterNextAffinePorts.payload x))t))(resume t o))d w
  (resolved(RadixScatterNextAffinePorts.mapped t)o)/\ d<=4*height t+7*f+8 /\ w+4<=(7*f+12)*leaves t.
Proof. intro Fit;destruct(@RadixScatterNextAffinePorts.execute f t Fit)as[d[w[F Bounds]]].
 pose proof(@protected_run _ _ alu RadixScatterNextAffinePorts.positive positive RadixScatterNextAffinePorts.table table alu_pol alu_table
 _ _ _ RadixScatterNextAffinePorts.look RadixScatterNextAffinePorts.handle RadixScatterNextAffinePorts.reply
 RadixScatterNextAffinePorts.first RadixScatterNextAffinePorts.second RadixScatterNextAffinePorts.act RadixScatterNextAffinePorts.merge
 (@RadixScatterNextAffinePorts.entered)ltac:(intros ? [] x;reflexivity)ltac:(intros ? [] l r;reflexivity)
 A _ _ _ _ o F)as Run.
 change (RadixScatterNextParallel.trail positive table(equation(obj(RadixScatterNextAffinePorts.raw t))(resume t o))d w
 (equation(node(Piece RadixScatterNextAffinePorts.Done)[obj(RadixScatterNextAffinePorts.restored(RadixScatterNextAffinePorts.mapped t))])o))in Run.
 rewrite raw_sort,restored_sort in Run;exists d,w;auto.
Qed.
Theorem resolve_bank {A:Set} f t(o:term symbol A):Forall(RadixScatterNextAffinePorts.fits f)(seq_of t)->
 exists d w,RAMPortTrace.path positive table
  (scatter_end sort (Some(rmap(fun x=>idle(RadixScatterNextAffinePorts.payload x))t))(resume t o))d w
  (resolved(RadixScatterNextAffinePorts.mapped t)o)/\ d<=4*height t+7*f+8 /\ w+4<=(7*f+12)*leaves t.
Proof. intro Fit;destruct (@guarded_resolve_bank A f t o Fit) as [d[w[R B]]].
 exists d,w;split;[apply RadixScatterNextParallel.actual,R|exact B]. Qed.

Print Assumptions resolve_bank.
