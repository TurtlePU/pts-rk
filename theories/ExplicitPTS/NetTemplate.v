From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetControl NetPropagate NetBatch NetGates NetCircuit NetCost NetEnv NetProgram NetBounds.
Import ListNotations.

(** The generator is a fixed finite set of control sites, one per node of
    its template. A site may install a fixed piece of circuit syntax, read
    a word at a fixed argument position, or connect two generated roots.
    Returning to a site never recreates a computed word by inspection. *)
Inductive link:=SerialLink|ParallelLink.
Definition connect_link b:=match b with SerialLink=>Seq|ParallelLink=>Par end.
Inductive stencil:=Fixed (p:code)|Immediate(slot:nat)|Link(b:link)(l r:stencil).
Fixpoint expand (r:stencil)(args:list(list bool)):=match r with Fixed p=>p|Immediate j=>Op(BroadcastWord(nth j args []))
  |Link b x y=>connect_link b(expand x args)(expand y args) end.
Fixpoint proper r n :=match r with Fixed _=>True|Immediate j=>j<n|Link _ x y=>proper x n /\proper y n end.
Fixpoint sites r:=match r with Fixed _=>1|Immediate j=>j+1|Link _ x y=>1+sites x+sites y end.
Definition arguments args:=chain(map stream args).
Inductive continuation:=Stop|RightSite(b:link)(r:stencil)(data:tree)(tail:continuation)
  |FinishLink(b:link)(left:code)(tail:continuation).
Inductive assembler:=Build(r:stencil)(data:tree)(k:continuation)|Ready(p:code)(k:continuation)
  |Wiping(p:code)(t:task)(k:continuation)|Dividing(b:link)(l r:stencil)(t:task)(k:continuation)
  |Fetching(m:machine)(k:continuation)|Reading(t:tree)(back:list bool)(k:continuation)|Restoring(back front:list bool)(k:continuation).
Definition step s:assembler*nat:=match s with
  |Build (Fixed p) t k=>(Wiping p(Job(Local Erase)t []) k,1)
  |Build (Immediate i) t k=>(Fetching(Begin(project i)t)k,1)
  |Build (Link b l r) t k=>(Dividing b l r (Job(Local Dup)t [])k,1)
  |Ready p (RightSite b r t k)=>(Build r t (FinishLink b p k),1)
  |Ready p (FinishLink b l k)=>(Ready(connect_link b l p) k,1)
  |Wiping p (Done []) k=>(Ready p k,1)
  |Wiping p t k=>let '(u,w):=tick t in (Wiping p u k,w)
  |Dividing b l r (Done [x;y]) k=>(Build l x (RightSite b r y k),1)
  |Dividing b l r t k=>let '(u,w):=tick t in(Dividing b l r u k,w)
  |Fetching(Return t)k=>(Reading t [] k,1)
  |Fetching m k=>let '(u,w):=NetCircuit.round m in(Fetching u k,w)
  |Reading(Bit b t) rev k=>(Reading t (b::rev) k,1)|Reading Nil rev k=>(Restoring rev [] k,1)
  |Restoring(b::rest) forward k=>(Restoring rest (b::forward) k,1)
  |Restoring [] forward k=>(Ready(Op(BroadcastWord forward))k,1)|_ =>(s,0) end.
Inductive steps:assembler->nat->nat->assembler->Prop:=same s:steps s 0 0 s
  |more s d v u w z:step s=(u,w)->steps u d v z->steps s (S d)(w+v)z.
Lemma through s d v t :steps s d v t->forall e a z,steps t e a z->steps s(d+e)(v+a)z.
Proof. induction 1;intros;cbn;auto;rewrite <-Nat.add_assoc;eapply more;eauto. Qed.
Lemma wiping p t d v :trace t d v []->forall k,steps(Wiping p t k)(S d)(S v)(Ready p k).
Proof. intros T;remember (@nil tree) as out eqn:U in T;induction T as [xs|t s d v w xs Live E T IH];subst;intros k.
  - eapply more with(w:=1);[reflexivity|constructor].
  - replace(S(w+v)) with(w+S v) by lia;eapply more;[destruct t;try(exfalso;eapply Live;reflexivity);cbn [step tick] in *;now rewrite E|auto]. Qed.
Lemma dividing b l r t d v x y :trace t d v [x;y]->forall k,steps(Dividing b l r t k)(S d)(S v)(Build l x (RightSite b r y k)).
Proof. intros T;remember [x;y] as out eqn:U in T;induction T as [xs|t s d v w xs Live E T IH];subst;intros k.
  - eapply more with(w:=1);[reflexivity|constructor].
  - replace(S(w+v)) with(w+S v) by lia;eapply more;[destruct t;try(exfalso;eapply Live;reflexivity);cbn [step tick] in *;now rewrite E|auto]. Qed.
Lemma fetching m d v x :NetCircuit.runs m d v x->forall k,steps(Fetching m k)(S d)(S v)(Reading x [] k).
Proof. induction 1 as [x|m s d v w x Live E T IH];intros k.
  - eapply more with(w:=1);[reflexivity|constructor].
  - replace(S(w+v)) with(w+S v) by lia;eapply more;[destruct m;try(exfalso;eapply Live;reflexivity);cbn [step NetCircuit.round] in *;now rewrite E|auto]. Qed.
Lemma restore_word xs :forall acc k,steps(Restoring xs acc k)(S(length xs))(S(length xs))(Ready(Op(BroadcastWord(rev xs++acc)))k).
Proof. induction xs;intros acc k;[eapply more with(w:=1);[reflexivity|constructor]|]. cbn [rev length];rewrite <-app_assoc;cbn [app];eapply more with(w:=1);[reflexivity|apply IHxs]. Qed.
Lemma read_word xs :forall back k,steps(Reading(stream xs)back k)(S(length xs))(S(length xs))(Restoring(rev xs++back)[]k).
Proof. induction xs;intros back k;[eapply more with(w:=1);[reflexivity|constructor]|]. cbn [rev length];rewrite <-app_assoc;cbn [app];eapply more with(w:=1);[reflexivity|apply IHxs]. Qed.
Definition generation_fee cap:=10*unit_span 0 cap+10*unit_work 0 cap+20*cap+30.
Theorem generate r args cap :proper r (length args)->fits_wire 0 cap (arguments args)->agents(arguments args)<=cap ->
  (forall i,i<length args->length(nth i args [])<=cap) ->forall k,exists d v,
    steps(Build r (arguments args)k)d v(Ready(expand r args)k) /\ d<=sites r*generation_fee cap /\v<=sites r*generation_fee cap.
Proof.
  intros P F A Bound;destruct F as [C [H S0]];assert (F:fits_wire 0 cap(arguments args)) by (repeat split;assumption).
  pose proof(height_size _ C);induction r as [p|i|b l L r R];intros k.
  - destruct(joined_erase _ C) as [d [v [T [D V]]]];eexists;eexists;split;[eapply more with(w:=1);[reflexivity|apply wiping;exact T]|cbn [sites];unfold generation_fee;lia].
  - assert (E:executes 0 cap (project i)(arguments args)(stream(nth i args []))).
    { unfold arguments;rewrite <-(map_nth stream args [] i);change(stream []) with Nil;apply select_field;[exact F|rewrite length_map;exact P]. }
    destruct E as [ds [vs [T [D V]]]];rewrite projection_cost in D,V.
    set(xs:=nth i args []);pose proof(fetching _ _ _ _ T k) as Get;pose proof(read_word xs [] k) as Rd;rewrite app_nil_r in Rd;
      pose proof(restore_word(rev xs) [] k) as Back;rewrite rev_involutive, app_nil_r,length_rev in Back.
    pose proof(through _ _ _ _ Get _ _ _ Rd) as Q;pose proof(through _ _ _ _ Q _ _ _ Back) as Finish.
    eexists;eexists;split;[eapply more with(w:=1);[reflexivity|exact Finish]|cbn [sites];unfold generation_fee;specialize(Bound i P);fold xs in Bound;nia].
  - destruct P as [Pl Pr];destruct(joined_copy _ C) as [dc [vc [Cp [Dc Vc]]]].
    destruct(L Pl (RightSite b r (arguments args) k)) as [dl [vl [Tl [Dl Vl]]]].
    destruct(R Pr (FinishLink b (expand l args) k)) as [dr [vr [Tr [Dr Vr]]]].
    pose proof(dividing b l r _ _ _ _ _ Cp k) as Start;pose proof(through _ _ _ _ Start _ _ _ Tl) as Left.
    assert (End:steps(Ready(expand r args)(FinishLink b (expand l args)k))1 1(Ready(expand(Link b l r)args)k)) by (eapply more with(w:=1);[reflexivity|constructor]).
    pose proof(through _ _ _ _ Tr _ _ _ End) as Right.
    eexists;eexists;split;[eapply more with(w:=1);[reflexivity|];eapply through;[exact Left|eapply more with(w:=1);[reflexivity|exact Right]]|].
    cbn [sites];rewrite !Nat.mul_add_distr_r;assert (3*cap+6<=generation_fee cap) by (unfold generation_fee;lia);lia.
Qed.
