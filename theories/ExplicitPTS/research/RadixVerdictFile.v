From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget CompactViews CompactMachine CompactScope ParallelJudgments RAMPortGraph RAMPortTrace.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixSortedRead RadixPorts SparseViewNames RadixVerdictRoots.
From PTSrk.ExplicitPTS.research Require RadixVerdictBank RadixVerdictHost RadixLevelHost RadixVerdictCatalog RadixCatalog
 RadixAddressed RadixOperands RadixLevelGather RadixStoredRead RadixLevelNames RadixRankBits RadixScatterNext RadixOccurrenceGroups.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
(** Fixed tests carry a previously computed structural bit. Their two names
    come from the same ordinary address. The comparison of their lengths
    reproduces the bit, including when the catalog has no operands. *)
Definition guard (b:bool):RadixVerdictRoots.pair:=(Root(Original 0)0,Root(Original 0)(if b then 0 else 1)).
Definition selected ts i j v:=RadixVerdictCatalog.pair_entry ts((i,v),(j,v)).
Definition prepare_row ts flags (r:ParallelJudgments.request)(e:RadixAddressed.slots)(closed:bool):RadixVerdictRoots.pair:=
 match r with
 |wants_type(descriptor _ (Some(beta _ v)))(statement_field _) _=>
  match e with None=>guard false|Some(i,j)=>if nth i flags false then
  if closed then selected ts i j v else guard false else selected ts i j(ClosedTarget.rank 0)end
 |_=>guard(bit_of r)end.
Fixpoint rows ts flags rs es cs:=match rs,es,cs with
 |[],[],[]=>[]|r::tl,e::et,c::ct=>prepare_row ts flags r e c::rows ts flags tl et ct
 |_,_,_=>[guard false]end.
Definition prepared f:=let ts:=RadixOperands.file_operands f in
 guard(scoped_file f)::rows ts(RadixAddressed.body_flags ts)(requests f)(RadixAddressed.request_links(RadixAddressed.assign_file f 0))(RadixAddressed.file_arguments f).
Lemma guard_exact old b:agree old(guard b)=b.
Proof. unfold agree,names_match,lengths_match,guard;destruct b;cbn [fst snd extent_of site_of];rewrite Nat.eqb_refl;reflexivity. Qed.
Lemma row_exact ts old flags r e c:RadixAddressed.names_request ts r e->
 agree old(prepare_row ts flags r e c)=RadixAddressed.addressed_bit flags(RadixCatalog.finish_catalog ts old)r e c.
Proof. destruct r as [src|src dest t|a b|v];try(intros _;apply guard_exact).
 destruct src as [o [[x|n x|b v]|]|rk];try(intros _;apply guard_exact).
 destruct dest;try(intros _;apply guard_exact). intros [i [j [-> [I J]]]].
 assert(B:forall v,RadixVerdictCatalog.live ts((i,v),(j,v))).
 { intro z;change (i<length ts /\ j<length ts);split;apply nth_error_Some;congruence. }
 unfold prepare_row,RadixAddressed.addressed_bit,RadixAddressed.flagged_application;destruct(nth i flags false);
 [destruct c|];try apply guard_exact;apply RadixVerdictCatalog.agreement,B.
Qed.
Lemma many_exact ts old flags rs es:Forall2(RadixAddressed.names_request ts)rs es->
 forall cs,forallb(agree old)(rows ts flags rs es cs)=RadixAddressed.all_bits flags(RadixCatalog.finish_catalog ts old)rs es cs.
Proof. induction 1;intros [|c cs];cbn [rows RadixAddressed.all_bits forallb];try reflexivity;
 try(rewrite guard_exact;reflexivity);rewrite row_exact,IHForall2 by assumption;reflexivity. Qed.
Theorem correct f old:forallb(agree old)(prepared f)=RadixAddressed.evaluate(fun ts=>RadixCatalog.finish_catalog ts old)f.
Proof.
 pose proof(@RadixAddressed.file_slots f 0 (RadixOperands.file_operands f) (fun i x H=>H))as [_ [_ Names]].
 unfold prepared,RadixAddressed.evaluate;cbn [forallb];rewrite guard_exact,many_exact by exact Names.
 destruct(scoped_file f);reflexivity.
Qed.
Lemma row_count ts flags rs es:Forall2(RadixAddressed.names_request ts)rs es->forall cs,
 Forall2 RadixAddressed.request_closure rs cs->length(rows ts flags rs es cs)=length rs.
Proof. induction 1;intros cs E;inversion E;subst;cbn [rows length];auto. Qed.
Lemma count f:length(prepared f)=S(length(requests f)).
Proof. pose proof(@RadixAddressed.file_slots f 0 (RadixOperands.file_operands f) (fun i x H=>H))as [_ [_ Names]].
 unfold prepared;cbn [length];f_equal;eapply row_count;[exact Names|apply RadixAddressed.file_arguments_exact]. Qed.

Theorem run {A:Set} lib old f coord h t(o:term RadixLevelHost.symbol A):
 let xs:=prepared lib in let a:=RadixLevelGather.aw coord in
 RadixRankBits.result t=map(RadixLevelNames.saved_name coord)old->RadixStoredRead.consistent old->
 Forall(fun p:site*nat=>RadixLevelGather.site_limit(fst p)<2^coord)old ->
 RadixScatterNext.address_width t a->RadixRankBits.width t f->Forall(fits f coord)xs->length xs<=2^h->
 exists parents q d w,RadixOccurrenceGroups.pack_rows h xs=Some parents /\ height parents<=h /\ packed coord h xs=Some q /\ height q<=S h /\
 let lens:=rmap(extent_test f)parents in
 RAMPortTrace.path RadixLevelHost.positive RadixLevelHost.table (RadixVerdictBank.start a f h t q lens o)d w
 (RadixVerdictHost.answer(RadixAddressed.evaluate(fun ts=>RadixCatalog.finish_catalog ts old)lib)o) /\
 d<=RadixVerdictBank.rounds a f h t q lens /\ w<=RadixVerdictBank.work a f h t q(length xs)lens.
Proof.
 intros xs a Data Old Limits Addr Width Fit Capacity.
 pose proof(@RadixOccurrenceGroups.pack_rows_contents _ h xs Capacity)as C;pose proof(@RadixOccurrenceGroups.pack_rows_height _ h xs)as H.
 destruct(RadixOccurrenceGroups.pack_rows h xs)as [p|]eqn:P;[|cbn [opt_contents]in C;unfold xs,prepared in C;discriminate].
 cbn [opt_contents opt_height]in C,H.
 destruct(@RadixVerdictRoots.run A f coord h old t p o Data Old Limits Addr Width ltac:(rewrite C;exact Fit) ltac:(rewrite C;exact Capacity))
 as [q [d [w [Q [Hs [Go [D W]]]]]]].
 exists p,q,d,w;split;[reflexivity|];split;[exact H|];split;[rewrite <-C;exact Q|];split;[exact Hs|].
 set(lens:=rmap(extent_test f)p);split;[rewrite <-correct;fold xs;rewrite <-C;exact Go|].
 split;[exact D|rewrite <-C;exact W].
Qed.
Print Assumptions correct.
Print Assumptions run.
