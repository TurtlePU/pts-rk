From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget CompactViews CompactMachine CompactScope ParallelJudgments RecordRequests.
From PTSrk.ExplicitPTS.research Require Import RadixPoolAssignment.
Import ListNotations.
Set Implicit Arguments.
Definition recognized (D:RadixPoolAssignment.declarations)(G:bank):=forall i,match D i,G i with Some _,ClosedTarget.node prod_tag _ _=>True|Some _,_=>False|None,ClosedTarget.node prod_tag _ _=>False|None,_=>True end.
Definition source_ok (c:candidate)(r:option producer):=match c with
 |descriptor _ (Some(beta _ v))=>exists b p a,r=Some(b,(p,a)) /\ RecordRequests.erase a=v|_=>r=None end.
Definition agrees(r:request)(e:edge):=match r with
 |wants_type(descriptor _ (Some(beta _ v)))(statement_field _) _=>exists b p a d,e=Some((b,(p,a)),d)/\RecordRequests.erase a=v
 |_=>e=None end.
Lemma internal q t:agrees(wants_type q inline_field t)None. Proof. destruct q as[o [[a|n a|b y]|]|];reflexivity. Qed.
Lemma source c p D h L G:recognized D G->source_ok(classifier(plan_code c h L G))(fields c p D).
Proof. intro Dir;destruct c;cbn [classifier plan_code fields source_ok];try reflexivity.
 - destruct name;cbn[read_occ];try reflexivity;destruct(k<?h);reflexivity.
 - repeat eexists;apply eq_sym,erased_plan.
 - specialize(Dir id);destruct(G id)as[| | |[| |]a z],(D id)as[[d b]|];cbn [classifier source_ok option_map]in *;try contradiction;try reflexivity.
   repeat eexists;apply eq_sym,erased_plan. Qed.
Lemma shared src r i t a b:source_ok src r->agrees(wants_type src(statement_field i)t)(add r(Some(a,b))).
Proof. destruct src as[o [[v|n v|z v]|]|rk];cbn[source_ok agrees];intro R;try(now subst r).
 destruct R as[B[P[C[-> Eq]]]];exists B,P,C,a;auto. Qed.
Theorem code_requests c:forall p D h L G,recognized D G->Forall2 agrees(obligations(plan_code c h L G))(edges c p D).
Proof. induction c;intros p D h L G Dir;cbn [plan_code obligations edges];try constructor;
 repeat first[apply Forall2_cons;[apply internal|]|apply Forall2_cons;[reflexivity|]|apply Forall2_app;[apply IHc1|apply IHc2];exact Dir|apply internal|reflexivity].
 specialize(Dir id)as At;destruct(G id)as[| | |[| |]a b],(D id)as[[d y]|];cbn[obligations]in *;try contradiction;
 constructor;try(apply IHc,Dir);try reflexivity;try solve[destruct(fields c(S p)D);reflexivity];apply shared,source,Dir.
Qed.
Lemma recognized_file lib:forall p,recognized(index lib p)(ParallelJudgments.declarations lib).
Proof. induction lib as[|prev IH c ty];intros p j;[exact I|];cbn [index ParallelJudgments.declarations];unfold store;destruct(j=?entries prev);[destruct ty as[| | |[| |]a b];exact I|apply IH]. Qed.
Theorem typed lib:forall p,Forall2 agrees(requests lib)(file lib p).
Proof. induction lib as[|prev IH c t];intro p;cbn [requests file];constructor;[apply internal|apply Forall2_app;[apply code_requests,recognized_file|apply IH]]. Qed.
Theorem at_request lib k o b v j t:nth_error(requests lib)k=Some(wants_type(descriptor o(Some(beta b v)))(statement_field j)t)->
 exists src arg a dst i h,nth_error(file lib 0)k=Some(Some((src,(arg,a)),dst)) /\nth_error(RadixAddressed.request_links(RadixAddressed.assign_file lib 0))k=Some(Some(i,h)) /\
 nth_error(RadixPoolSites.file_at lib 0)i=Some(true,src) /\nth_error(RadixPoolSites.file_at lib 0)h=Some(false,dst) /\In(arg,a)(RadixArgumentLayout.records lib 0)/\ RecordRequests.erase a=v.
Proof. intro At;destruct(@RadixAddressed.aligned_at _ _ _ _ _ (typed lib 0)k _ At)as[e[Raw Arg]];
 destruct Arg as[src[p[a[d[-> Eq]]]]];destruct(@RadixAddressed.aligned_at _ _ _ _ _ (assigned lib)k _ Raw)as[s[Slot Align]];
 destruct s as[[i h]|];try contradiction;destruct Align as[B[D M]];exists src,p,a,d,i,h;auto 8. Qed.
Print Assumptions at_request.
