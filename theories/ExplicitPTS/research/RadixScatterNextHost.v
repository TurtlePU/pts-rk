From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts RadixReplyTraversal RadixOpenPorts RadixScatterNextOpen.
From PTSrk.ExplicitPTS.research Require RadixScatterNext RadixLevelHost RadixRankPorts RadixRankBits.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.

Definition plug {A:Set}(archive_out o:term RadixLevelHost.symbol A)(b:bool):=if b then archive_out else o.
Definition begin {A:Set} aw t q (archive_out o:term RadixLevelHost.symbol A):=
 graft RadixLevelHost.next (plug archive_out o) (RadixScatterNext.begin aw t q (var true)(var false)).
Definition delivered {A:Set} aw t q (archive_out o:term RadixLevelHost.symbol A):=
 graft RadixLevelHost.next (plug archive_out o) (RadixScatterNext.delivered aw t q (var true)(var false)).
Lemma enabled q:snd(advance RadixScatterNext.act q)=1.
Proof. destruct q as [t a|t|t|s];[reflexivity|destruct t;reflexivity|destruct t as [[x y]|l r];reflexivity|].
 unfold advance;cbn [RadixScatterNext.act];destruct(RadixScatterNext.small s);reflexivity. Qed.
Definition release_mode (saved:bool):=if saved then RadixScatterNext.ReleaseSaved else RadixScatterNext.Release.
Definition start_mode {A:Set} saved aw t q (a o:term RadixLevelHost.symbol A):=
 graft RadixLevelHost.next (plug a o) (equation(rename RadixScatterNext.Rank(material(RadixRankPorts.tree t)))
  (RadixScatterNext.bus RadixScatterNext.Build[material(RadixScatterNext.asks q);
   RadixScatterNext.bus(release_mode saved)[rename RadixScatterNext.Sort(RadixPorts.counter(S aw));var true;var false]])).
Definition finish_mode {A:Set} (saved:bool) aw t q (a o:term RadixLevelHost.symbol A):=
 graft RadixLevelHost.next(plug a o)(if saved then RadixScatterNext.delivered_saved aw t q (var true)(var false)
   else RadixScatterNext.delivered aw t q (var true)(var false)).
Theorem dispatch_mode {A:Set} saved aw vw t q(archive_out o:term RadixLevelHost.symbol A):
 RadixScatterNext.address_width t aw->RadixRankBits.width t vw->Forall(fun x:bytes*bytes=>length(fst x)=aw)(seq_of q)->
 exists d w,
 RAMPortTrace.path RadixLevelHost.positive RadixLevelHost.table(start_mode saved aw t q archive_out o)d w(finish_mode saved aw t q archive_out o) /\
 d<=3*Nat.max(RadixRankPorts.height t)(RadixPartition.height q)+2*vw+2*aw+9 /\
 w<=(2*vw+2*aw+8)*RadixRankPorts.leaves t+(2*aw+6)*RadixPartition.leaves q.
Proof.
 intros Addr RankWidth QS;destruct(@RadixScatterNext.write_exec t aw vw Addr RankWidth)as [dw [ww [WR [D W]]]].
 destruct(@RadixScatterNext.ask_exec q aw QS)as [dq [wq [QR [E F]]]].
 destruct(@fork_run _ _ _ RadixScatterNext.act RadixScatterNext.join (RadixScatterNext.Both t q) _ _ _ _ _ _ _ _ _ eq_refl WR QR)as [g [Go B]].
 set(f:=plug archive_out o).
 set(cnt:=rename RadixScatterNext.Sort(@RadixPorts.counter bool(S aw))).
 set(cont:=RadixScatterNext.bus(release_mode saved)[cnt;var true;var false]).
 set(wire:=sub_term f(rename RadixLevelHost.next cont)).
 assert (Left:forall(T:Set) k v(r o:term RadixScatterNext.symbol T),encounter RadixScatterNext.positive RadixScatterNext.table(material(RadixScatterNext.result_lit v))(agent(RadixScatterNext.first k)[r;o])=Some(equation r(agent(RadixScatterNext.second k v)[o]))).
 { intros T [] [z [a|]];reflexivity. }
 assert (Join:forall(T:Set)k p v(o:term RadixScatterNext.symbol T),encounter RadixScatterNext.positive RadixScatterNext.table(material(RadixScatterNext.result_lit v))(agent(RadixScatterNext.second k p)[o])=Some(RadixScatterNext.drawing(Returned(RadixScatterNext.join k p v))o)).
 { intros T [] [z [a|]][p [b|]];reflexivity. }
 pose proof(@installed_active _ _ RadixLevelHost.next RadixScatterNext.positive RadixLevelHost.positive RadixScatterNext.table RadixLevelHost.table RadixLevelHost.next_positive RadixLevelHost.next_hit
  _ _ _ RadixScatterNext.look RadixScatterNext.op RadixScatterNext.result_lit RadixScatterNext.first RadixScatterNext.second RadixScatterNext.act RadixScatterNext.join enabled (@RadixScatterNext.entered) Left Join A _ _ _ _ wire Go)as P.
 unfold wire in P;rewrite <-!graft_draw in P;rewrite RadixScatterNext.writes_parts,RadixScatterNext.ask_parts in P;cbn [RadixScatterNext.join fst snd append] in P.
 change(RAMPortTrace.path RadixLevelHost.positive RadixLevelHost.table
  (graft RadixLevelHost.next f(equation(material(RadixScatterNext.lanes t))(RadixScatterNext.bus RadixScatterNext.Build[material(RadixScatterNext.asks q);cont])))g (1+(ww+wq+2))
  (graft RadixLevelHost.next f(equation(RadixScatterNext.bus(RadixScatterNext.Out true)[material(RadixScatterNext.tree(Fork(RadixScatterNext.writes t)(RadixScatterNext.queries q)));material(RadixScatterNext.tree(RadixScatterNext.archives t))])cont)))in P.
 rewrite RadixScatterNext.rank_tree,!RadixScatterNext.sort_tree in P. exists(g+1),(1+(ww+wq+2)+1);split;[|lia].
 eapply RAMPortTrace.link;[exact P|]. apply RAMPortTrace.one,firing.
 apply (@graft_hit _ _ RadixLevelHost.next RadixScatterNext.positive RadixLevelHost.positive RadixScatterNext.table RadixLevelHost.table RadixLevelHost.next_positive RadixLevelHost.next_hit
   bool A f _ _ (if saved then RadixScatterNext.delivered_saved aw t q (var true)(var false) else RadixScatterNext.delivered aw t q (var true)(var false)));destruct saved;reflexivity.
Qed.
Theorem dispatch {A:Set} aw vw t q(archive_out o:term RadixLevelHost.symbol A):
 RadixScatterNext.address_width t aw->RadixRankBits.width t vw->Forall(fun x:bytes*bytes=>length(fst x)=aw)(seq_of q)->
 exists d w,
 RAMPortTrace.path RadixLevelHost.positive RadixLevelHost.table(begin aw t q archive_out o)d w(delivered aw t q archive_out o) /\
 d<=3*Nat.max(RadixRankPorts.height t)(RadixPartition.height q)+2*vw+2*aw+9 /\
 w<=(2*vw+2*aw+8)*RadixRankPorts.leaves t+(2*aw+6)*RadixPartition.leaves q.
Proof. apply(@dispatch_mode A false). Qed.
Print Assumptions dispatch.
From PTSrk.ExplicitPTS Require Import RAMPortFusion.
From PTSrk.ExplicitPTS.research Require Import RadixScatter.
Definition rank s:=RadixLevelHost.Adj(RadixAdjacentPorts.R s).
Definition continuation {A:Set} aw q (archive_out o:term RadixLevelHost.symbol A):=
 node(RadixLevelHost.Next RadixScatterNext.Build)
 [rename RadixLevelHost.next (material(RadixScatterNext.asks q));
 node(RadixLevelHost.Next RadixScatterNext.Release)[rename RadixLevelHost.sort(RadixPorts.counter(S aw));archive_out;o]].
Lemma sort_counter {A B:Set}(f:A->term RadixLevelHost.symbol B)h:
 sub_term f(rename RadixLevelHost.sort(RadixPorts.counter h))=rename RadixLevelHost.sort(RadixPorts.counter h).
Proof. induction h;cbn [RadixPorts.counter rename sub_term map];congruence. Qed.
Lemma sort_tree {A B:Set}(f:A->term RadixLevelHost.symbol B)t:
 sub_term f(rename RadixLevelHost.sort(RadixPorts.tree t))=rename RadixLevelHost.sort(RadixPorts.tree t).
Proof. revert f;induction t as [[k x]|l L r R];intro f.
 - cbn [RadixPorts.tree rename sub_term map]. assert (Word:forall bs,sub_term f(rename RadixLevelHost.sort(RadixPorts.bits bs))=rename RadixLevelHost.sort(RadixPorts.bits bs)).
   { induction bs;cbn [RadixPorts.bits rename sub_term map];congruence. } now rewrite !Word.
 - cbn [RadixPorts.tree RadixPorts.fork_term rename sub_term map];rewrite L,R;reflexivity.
Qed.
Lemma on_rank {A:Set} aw t q (a o:term RadixLevelHost.symbol A):
 begin aw t q a o=equation(rename rank(material(RadixRankPorts.tree t)))(continuation aw q a o).
Proof.
 unfold begin,RadixScatterNext.begin,graft,continuation,RadixScatterNext.bus;cbn [place sub_graph rename sub_term map].
 rewrite !rename_twice;change (fun x=>RadixLevelHost.next(RadixScatterNext.Sort x))with RadixLevelHost.sort.
 rewrite !lit_term,!sub_material,sort_counter;reflexivity.
Qed.
Lemma on_gather {A:Set} aw t q (a o:term RadixLevelHost.symbol A):
 delivered aw t q a o=beside
 (scatter_start RadixLevelHost.sort (S aw)(Some(Fork(RadixScatterNext.writes t)(RadixScatterNext.queries q)))o)
 (equation(rename RadixLevelHost.sort(RadixPorts.tree(RadixScatterNext.archives t)))a).
Proof.
 unfold delivered,RadixScatterNext.delivered,graft,scatter_start;cbn [place sub_graph rename sub_term map].
 rewrite !rename_twice;change (fun x=>RadixLevelHost.next(RadixScatterNext.Sort x))with RadixLevelHost.sort.
 rewrite sort_counter,!sort_tree;reflexivity.
Qed.
Print Assumptions on_gather.

Definition saved_continuation {A:Set} aw q (archive_out o:term RadixLevelHost.symbol A):=
 node(RadixLevelHost.Next RadixScatterNext.Build)
 [rename RadixLevelHost.next (material(RadixScatterNext.asks q));
 node(RadixLevelHost.Next RadixScatterNext.ReleaseSaved)[rename RadixLevelHost.sort(RadixPorts.counter(S aw));archive_out;o]].
Lemma on_saved_rank {A:Set} aw t q (a o:term RadixLevelHost.symbol A):
 start_mode true aw t q a o=equation(rename rank(material(RadixRankPorts.tree t)))(saved_continuation aw q a o).
Proof.
 unfold start_mode,release_mode,graft,saved_continuation,RadixScatterNext.bus;cbn [place sub_graph rename sub_term map].
 rewrite !rename_twice;change (fun x=>RadixLevelHost.next(RadixScatterNext.Sort x))with RadixLevelHost.sort.
 rewrite !lit_term,!sub_material,sort_counter;reflexivity.
Qed.
Lemma on_saved_gather {A:Set} aw t q (a o:term RadixLevelHost.symbol A):
 finish_mode true aw t q a o=beside
 (equation a(rename RadixLevelHost.sort(RadixPorts.tree(RadixScatterNext.archives t))))
 (scatter_start RadixLevelHost.sort (S aw)(Some(Fork(RadixScatterNext.writes t)(RadixScatterNext.queries q)))o).
Proof.
 unfold finish_mode,RadixScatterNext.delivered_saved,graft,scatter_start;cbn [place sub_graph rename sub_term map].
 rewrite !rename_twice;change (fun x=>RadixLevelHost.next(RadixScatterNext.Sort x))with RadixLevelHost.sort.
 rewrite sort_counter,!sort_tree;reflexivity.
Qed.
Theorem dispatch_saved {A:Set} aw vw t q(archive_out o:term RadixLevelHost.symbol A):
 RadixScatterNext.address_width t aw->RadixRankBits.width t vw->Forall(fun x:bytes*bytes=>length(fst x)=aw)(seq_of q)->
 exists d w,
 RAMPortTrace.path RadixLevelHost.positive RadixLevelHost.table(equation(rename rank(material(RadixRankPorts.tree t)))(saved_continuation aw q archive_out o))d w
 (beside(equation archive_out(rename RadixLevelHost.sort(RadixPorts.tree(RadixScatterNext.archives t))))
   (scatter_start RadixLevelHost.sort (S aw)(Some(Fork(RadixScatterNext.writes t)(RadixScatterNext.queries q)))o)) /\
 d<=3*Nat.max(RadixRankPorts.height t)(RadixPartition.height q)+2*vw+2*aw+9 /\
 w<=(2*vw+2*aw+8)*RadixRankPorts.leaves t+(2*aw+6)*RadixPartition.leaves q.
Proof. rewrite <-on_saved_rank,<-on_saved_gather;apply dispatch_mode. Qed.
Print Assumptions dispatch_saved.

Definition returned_bank {A:Set} (main archive:RadixScatterNext.rows)(o:term RadixLevelHost.symbol A):=
 equation(node(RadixLevelHost.Next(RadixScatterNext.Out true))
 [rename RadixLevelHost.sort(RadixPorts.tree main);rename RadixLevelHost.sort(RadixPorts.tree archive)])o.
Definition collect_input {A:Set} t q (o:term RadixLevelHost.symbol A):=
 equation(rename rank(material(RadixRankPorts.tree t)))(node(RadixLevelHost.Next RadixScatterNext.Build)
 [rename RadixLevelHost.next(material(RadixScatterNext.asks q));o]).
Lemma body_run {A:Set} q d w b (o:term RadixLevelHost.symbol A):
 finishes RadixScatterNext.act RadixScatterNext.join(Job q)d w b->
 RAMPortTrace.path RadixLevelHost.positive RadixLevelHost.table
 (equation(rename RadixLevelHost.next(material(RadixScatterNext.look q)))
  (agent(form RadixLevelHost.next(RadixScatterNext.op q))[o]))d w
 (equation(rename RadixLevelHost.next(material(RadixScatterNext.result_lit b)))o).
Proof.
 intro Go;rewrite !lit_term;exact (@installed_active _ _ RadixLevelHost.next RadixScatterNext.positive
   RadixLevelHost.positive RadixScatterNext.table RadixLevelHost.table RadixLevelHost.next_positive RadixLevelHost.next_hit
  _ _ _ RadixScatterNext.look RadixScatterNext.op RadixScatterNext.result_lit RadixScatterNext.first RadixScatterNext.second
  RadixScatterNext.act RadixScatterNext.join enabled (@RadixScatterNext.entered)
  ltac:(intros ? [] [r [a|]];reflexivity) ltac:(intros ? [] [r [a|]] [s [b'|]];reflexivity) A (Job q) d w b o Go).
Qed.
Lemma exposed_result {A:Set} m a (o:term RadixLevelHost.symbol A):
 equation(rename RadixLevelHost.next(material(RadixScatterNext.result_lit(m,Some a))))o=returned_bank m a o.
Proof. unfold RadixScatterNext.result_lit,RadixScatterNext.parts,returned_bank;cbn [fst snd RadixScatterNext.has RadixScatterNext.optional material rename map].
 rewrite !RadixScatterNext.sort_tree,!rename_twice;reflexivity. Qed.
Theorem collect_into {A:Set} aw vw t q(o:term RadixLevelHost.symbol A):
 RadixScatterNext.address_width t aw->RadixRankBits.width t vw->Forall(fun x:bytes*bytes=>length(fst x)=aw)(seq_of q)->
 exists d w,RAMPortTrace.path RadixLevelHost.positive RadixLevelHost.table (collect_input t q o)d w
 (returned_bank(Fork(RadixScatterNext.writes t)(RadixScatterNext.queries q))(RadixScatterNext.archives t)o) /\
 d<=3*Nat.max(RadixRankPorts.height t)(RadixPartition.height q)+2*vw+2*aw+8 /\
 w<=(2*vw+2*aw+8)*RadixRankPorts.leaves t+(2*aw+6)*RadixPartition.leaves q.
Proof.
 intros Addr RankWidth QS;destruct(@RadixScatterNext.write_exec t aw vw Addr RankWidth)as [dw [ww [WR [D W]]]].
 destruct(@RadixScatterNext.ask_exec q aw QS)as [dq [wq [QR [E F]]]].
 destruct(@fork_run _ _ _ RadixScatterNext.act RadixScatterNext.join (RadixScatterNext.Both t q)
  _ _ _ _ _ _ _ _ _ eq_refl WR QR)as [g [Go B]].
 pose proof(body_run o Go)as P;rewrite RadixScatterNext.writes_parts,RadixScatterNext.ask_parts in P;cbn [RadixScatterNext.join fst snd append] in P;
 match type of P with RAMPortTrace.path _ _ ?start ?d ?w _=>change(RAMPortTrace.path RadixLevelHost.positive RadixLevelHost.table start d w (equation(rename RadixLevelHost.next(material(RadixScatterNext.result_lit(Fork(RadixScatterNext.writes t)(RadixScatterNext.queries q),Some(RadixScatterNext.archives t)))))o))in P end;rewrite exposed_result in P;exists g,(1+(ww+wq+2));split;[|lia].
 unfold collect_input;cbn [RadixScatterNext.look RadixScatterNext.op] in P.
 rewrite RadixScatterNext.rank_tree,rename_twice in P.
 unfold form,agent in P;cbn [kind stored map List.app] in P;rewrite (lit_term RadixLevelHost.next (RadixScatterNext.asks q));exact P.
Qed.
Theorem terminal_into {A:Set} aw vw t(o:term RadixLevelHost.symbol A):
 RadixScatterNext.address_width t aw->RadixRankBits.width t vw->
 exists d w,RAMPortTrace.path RadixLevelHost.positive RadixLevelHost.table
 (equation(rename rank(material(RadixRankPorts.tree t)))(node(RadixLevelHost.Next RadixScatterNext.Collect)[o]))d w
 (returned_bank(RadixScatterNext.writes t)(RadixScatterNext.archives t)o) /\
 d<=3*RadixRankPorts.height t+2*vw+2*aw+5 /\ w+3<=(2*vw+2*aw+8)*RadixRankPorts.leaves t.
Proof. intros Addr RankWidth;destruct(@RadixScatterNext.write_exec t aw vw Addr RankWidth)as [d [w [Go Bound]]].
 pose proof(body_run o Go)as P;rewrite RadixScatterNext.writes_parts,exposed_result in P.
 cbn [RadixScatterNext.look] in P;rewrite RadixScatterNext.rank_tree,rename_twice in P.
 exists d,w;split;[exact P|exact Bound].
Qed.
Print Assumptions collect_into.
Print Assumptions terminal_into.
