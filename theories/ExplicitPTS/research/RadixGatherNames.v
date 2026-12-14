From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetNumerals RAMPortGraph RAMPortTrace.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts RadixGroups
 SparseViewNames RadixLookup RadixLevelGather RadixPaddedGather RadixReplyMachine RadixReplyRows RadixReplyValues
 RadixGatherPorts RadixGatherPairPorts RadixGatherReads.
From PTSrk.ExplicitPTS.research Require RadixScatterPairPorts.
Import ListNotations.
Set Implicit Arguments.

Definition suffix w (x:bytes):=skipn(S w)x.
Definition field_value w v x:=fill v(firstn v(suffix w x)).
Lemma field_width w v x:length(field_value w v x)=v.
Proof. unfold field_value;apply fill_length;rewrite length_firstn;lia. Qed.
Lemma field_exact w v x:length(suffix w x)<=v -> number(field_value w v x)=number(suffix w x).
Proof. intro W;unfold field_value,fill;rewrite firstn_all2,number_app,zero_tail by exact W;lia. Qed.
Lemma suffix_write f a:suffix(aw f)(write f a)=numeral(snd a).
Proof. unfold suffix,write;cbn [skipn];apply drop_bits. Qed.
Lemma suffix_query f h i s:suffix(aw f)(query f h i s)=digits h i.
Proof. unfold suffix,query;cbn [skipn];apply drop_bits. Qed.
Lemma writes_fit f h old ds v :value_width old<=v ->
 forall x,In x(RadixLevelGather.packets f h old ds)->ask x=false->length(suffix(aw f)x)<=v.
Proof.
 intros W x I Q;unfold RadixLevelGather.packets in I;apply in_app_or in I as [I|I].
 - rewrite <-in_rev in I;apply in_map_iff in I as [a [<- I]];rewrite suffix_write;pose proof(value_size old a I);lia.
 - pose proof (only_queries f h ds 0) as E;rewrite <-E in I;apply filter_In in I as [_ D];congruence.
Qed.
Definition inspect f:=comparison true (aw f) 0.
Definition half f v xs q:=child_response (aw f) v (inspect f)(field_value(aw f)v)xs q.
Lemma exact_half f v h old ds i s :Forall(fun a:site*nat=>site_limit(fst a)<2^f)old ->
 site_limit s<2^f -> value_width old<=v ->
 number(snd(half f v (RadixLevelGather.packets f h old ds)(query f h i s)))=read_name old s.
Proof.
 intros Fit S V. set (xs:=RadixLevelGather.packets f h old ds). set (q:=query f h i s).
 pose proof(@exact_query f h old ds i s Fit S) as E. fold xs q in E.
 unfold half,child_response,inspect;rewrite dispatch_response.
 destruct(reference true (aw f) 0 xs q)as [x|]eqn:R;[|cbn [render snd tl];rewrite zero_tail;exact E].
 change (number(field_value(aw f)v x)=read_name old s).
 rewrite field_exact;[exact E|]. eapply writes_fit;[exact V| |].
 all:rewrite exact_read in R;apply last_member,filter_In in R as [M Eq].
 - exact M.
 - apply Nat.eqb_eq,same_key in Eq;tauto.
Qed.

Definition slots f h data vs w start (parents:list site):list requests:=
 let fix go i ss:=match ss with []=>[]|s::rest=>
 ((query f h i(resolve data vs w(child w s false)),
   query f h(S i)(resolve data vs w(child w s true))),RadixLevelGather.bits f s)::go(S(S i))rest end in go start parents.
Lemma slot_queries f h data vs w ss :forall i,
 requested(slots f h data vs w i ss)=queries f h i(destinations data vs w ss).
Proof. induction ss;intro i;[reflexivity|]. cbn [slots requested RadixScatterPair.children map destinations flat_map List.app queries fst snd];apply f_equal2;[reflexivity|];apply f_equal2;[reflexivity|];apply IHss. Qed.
Lemma slot_sites f h data vs w ss :forall i,map snd(slots f h data vs w i ss)=map (RadixLevelGather.bits f) ss.
Proof. induction ss;intro i;[reflexivity|];cbn;f_equal;apply IHss. Qed.
Lemma slot_count f h data vs w ss:forall i,length(slots f h data vs w i ss)=length ss.
Proof. induction ss;intros;cbn;auto. Qed.
Lemma query_cursors f h ss:forall i,map(suffix(aw f))(queries f h i ss)=map(digits h)(seq i(length ss)).
Proof. induction ss;intro i;cbn [queries length map seq];[reflexivity|];rewrite suffix_query,IHss;reflexivity. Qed.
Lemma query_count f h ss:forall i,length(queries f h i ss)=length ss.
Proof. induction ss;intros;cbn;auto. Qed.
Definition ranked_input f v xs rs:=map(make_record (aw f) v (inspect f)(field_value(aw f)v)xs)rs.
Definition semantic_pair(r:RadixScatterPairPorts.record):= (number(snd(fst(fst r))),number(snd(snd(fst r)))).
Theorem level_half_names f v h data vs w old parents:
 let ds:=destinations data vs w parents in let xs:=RadixLevelGather.packets f h old ds in
 Forall(fun a:site*nat=>site_limit(fst a)<2^f)old ->
 Forall(fun s=>site_limit s<2^f)ds -> value_width old<=v ->
 map semantic_pair(ranked_input f v xs(slots f h data vs w 0 parents))=
 map (successors data vs w old)parents.
Proof.
 intros ds xs Fit Req V. assert (Aux:forall ps i,Forall(fun s=>site_limit s<2^f)(destinations data vs w ps) ->
 map semantic_pair(ranked_input f v xs(slots f h data vs w i ps))=map(successors data vs w old)ps).
 { induction ps as [|s ps IH];intros i Good;[reflexivity|].
   inversion Good as [|? ? L Tail];inversion Tail as [|? ? R Rest];subst.
   cbn [slots ranked_input map];f_equal;[|apply IH;exact Rest].
   unfold semantic_pair,make_record;cbn [fst snd]. unfold successors,read.
   apply f_equal2;apply (@exact_half f v h old ds);assumption. }
 apply Aux,Req.
Qed.
Print Assumptions level_half_names.
