From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixIndexSocket.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive tag:Set:=Resources|Advance|Twins|Casted|Done.
Definition local t:RadixIndexSocket.label:=match t with Resources=>RadixIndexSocket.C RadixIndexSocket.Resources|Advance=>RadixIndexSocket.C RadixIndexSocket.Advance
 |Twins=>RadixIndexSocket.choice(RadixChoicePorts.C RadixChoicePorts.Twins)|Casted=>RadixIndexSocket.K(RadixResolvePorts.C RadixResolvePorts.Casted)
 |Done=>RadixIndexSocket.choice(RadixChoicePorts.C RadixChoicePorts.Done)end.
Definition view s:=match s with RadixResolvePorts.Old(RadixChoiceLookup.Old(RadixChoicePorts.C RadixChoicePorts.Twins))=>Some Twins
 |RadixResolvePorts.Old(RadixChoiceLookup.Old(RadixChoicePorts.C RadixChoicePorts.Done))=>Some Done
 |RadixResolvePorts.C RadixResolvePorts.Casted=>Some Casted|_=>None end.
Definition extra k n:=match local k with RadixIndexSocket.K s=>RadixIndexSocket.more s n|RadixIndexSocket.C c=>RadixIndexSocket.own c n end.
Lemma found s n g:RadixIndexSocket.more s n=Some g->exists t,view s=Some t /\extra t n=Some g.
Proof. destruct s as[[[a|m|c]|c]|d|d|c];try discriminate;destruct c,n;try discriminate. all:intros E;eexists;split;[reflexivity|exact E]. Qed.
Lemma blocked s:RadixIndexSocket.more s RadixIndexSocket.Resources=None /\RadixIndexSocket.more s RadixIndexSocket.Advance=None.
Proof. destruct s as[[[a|m|c]|c]|d|d|c];try destruct c;split;reflexivity. Qed.
Section Host.
Context {S:Set}(resolve:RadixResolvePorts.label->S)(resources advance:S)(see:S->option tag)
(ps:S->bool)(ar:S->nat)(src:S->S->option(graph@{Set Set Set Set} S nat)).
Definition from t:=match local t with RadixIndexSocket.K s=>resolve s|RadixIndexSocket.C RadixIndexSocket.Resources=>resources|_=>advance end.
Hypotheses (reflected:forall s,see(resolve s)=view s)(res_seen:see resources=Some Resources)(adv_seen:see advance=Some Advance)
(exact_tag:forall s k,see s=Some k->from k=s).
Hypotheses(rp:forall s,ps(resolve s)=RadixResolvePorts.pos s)(ra:forall s,ar(resolve s)=RadixResolvePorts.aux s)
(pres:ps resources=true)(ares:ar resources=14)(padv:ps advance=false)(aadv:ar advance=0).
Inductive label:Set:=Old(s:S)|New(s:RadixIndexSocket.cmd).
Definition pos k:=match k with Old s=>ps s|New c=>RadixIndexSocket.pos(RadixIndexSocket.C c)end.
Definition aux k:=match k with Old s=>ar s|New c=>RadixIndexSocket.aux(RadixIndexSocket.C c)end.
Definition socket s:=match s with RadixIndexSocket.K r=>Old(resolve r)|RadixIndexSocket.C RadixIndexSocket.Resources=>Old resources
 |RadixIndexSocket.C RadixIndexSocket.Advance=>Old advance|RadixIndexSocket.C n=>New n end.
Lemma installed_tag t:socket(local t)=Old(from t). Proof. destruct t;reflexivity. Qed.
Lemma pol s:pos(socket s)=RadixIndexSocket.pos s. Proof. destruct s as[s|c];[apply rp|destruct c;auto]. Qed.
Lemma arity s:aux(socket s)=RadixIndexSocket.aux s. Proof. destruct s as[s|c];[apply ra|destruct c;auto]. Qed.
Definition bridge (p n:option tag):=match p,n with Some Resources,Some Advance=>option_map(place socket)(RadixIndexSocket.own RadixIndexSocket.Resources RadixIndexSocket.Advance)|_,_=>None end.
Definition table(p n:label):=match p,n with Old x,Old y=>match src x y with Some g=>Some(place Old g)|None=>bridge(see x)(see y)end
 |Old x,New y=>match see x with Some t=>option_map(place socket)(extra t y)|None=>None end
 |New x,New y=>option_map(place socket)(RadixIndexSocket.own x y)|_,_=>None end.
Lemma old_hit p n g:src p n=Some g->table(Old p)(Old n)=Some(place Old g). Proof. intro E;unfold table;now rewrite E. Qed.
Hypothesis(rh:forall p n g,RadixResolvePorts.table p n=Some g->src(resolve p)(resolve n)=Some(place resolve g)).
Hypothesis(boundary:src resources advance=None).
Lemma installed p n g:RadixIndexSocket.table p n=Some g->table(socket p)(socket n)=Some(place socket g).
Proof. destruct p as[x|x],n as[y|y];try discriminate.
 - rewrite RadixIndexSocket.original;destruct(RadixResolvePorts.table x y)as[z|]eqn:R;try discriminate;intros E;injection E as <-;
   cbn[socket];rewrite(@old_hit (resolve x) (resolve y) (place resolve z) (@rh x y z R)),!place_twice;reflexivity.
 - intros E;change(RadixIndexSocket.more x y=Some g)in E;destruct(@found x y g E)as[t[T Row]];destruct(blocked x)as[B A];destruct y;try congruence;cbn[socket table];rewrite reflected,T,Row;reflexivity.
 - destruct x,y;try discriminate;intros E;injection E as <-;cbn[socket table];try rewrite boundary,res_seen,adv_seen;reflexivity. Qed.
Definition valid p n g cap:=pos p=true /\pos n=false /\Permutation.Permutation(free_names g)(seq 0(aux p+aux n)) /\bound_linear g /\graph_arity aux g=true /\size g<=cap.
Lemma moved p n g cap:RadixIndexSocket.table p n=Some g->12<=cap->valid(socket p)(socket n)(place socket g)cap.
Proof. intros E K;destruct(@embedded _ _ socket RadixIndexSocket.pos pos RadixIndexSocket.aux aux RadixIndexSocket.table 12 p n g pol arity RadixIndexSocket.signature E)as[P[N[V[D[A Z]]]]];unfold valid;repeat split;try assumption;lia. Qed.
Theorem signature cap:rules_well_formed ps ar src cap->12<=cap->rules_well_formed pos aux table cap.
Proof. intros WF K [p|p][n|n]g E;try discriminate.
 - cbn[table]in E;destruct(src p n)as[z|]eqn:R.
   + injection E as <-;exact(@embedded _ _ Old ps pos ar aux src cap p n z(fun _=>eq_refl)(fun _=>eq_refl)WF R).
   + unfold bridge in E;destruct(see p)as[t|]eqn:P;try discriminate;destruct t;try discriminate;destruct(see n)as[t|]eqn:N;try discriminate;destruct t;try discriminate;
     rewrite <-(@exact_tag _ _ P),<-(@exact_tag _ _ N);
     change(option_map(place socket)(RadixIndexSocket.own RadixIndexSocket.Resources RadixIndexSocket.Advance)=Some g)in E;
     destruct(RadixIndexSocket.own RadixIndexSocket.Resources RadixIndexSocket.Advance)as[z|]eqn:B;try discriminate;injection E as <-;
     exact(@moved(local Resources)(local Advance)z cap B K).
 - cbn[table]in E;destruct(see p)as[t|]eqn:T;try discriminate;destruct(extra t n)as[z|]eqn:R;try discriminate;injection E as <-.
   rewrite <-(@exact_tag p t T),<-installed_tag;pose proof(@moved(local t)(RadixIndexSocket.C n)z cap)as H;
   assert(M:RadixIndexSocket.table(local t)(RadixIndexSocket.C n)=Some z)by(destruct t;exact R);specialize(H M K);
   destruct n;try exact H;unfold valid in H|-*;cbn[pos aux RadixIndexSocket.aux RadixIndexSocket.pos socket]in H|-*;rewrite ?padv,?pres,?aadv,?ares in H;exact H.
 - cbn[table]in E;destruct(RadixIndexSocket.own p n)as[z|]eqn:R;try discriminate;injection E as <-;pose proof(@moved(RadixIndexSocket.C p)(RadixIndexSocket.C n)z cap R K)as H;
   destruct p,n;try discriminate;try exact H;unfold valid in H|-*;cbn[pos aux RadixIndexSocket.aux RadixIndexSocket.pos socket]in H|-*;rewrite ?padv,?pres,?aadv,?ares in H;exact H. Qed.
End Host.
Print Assumptions signature.
