From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.

(** [K] is the local continuation retained at a fork. Each child may
    receive a different request. An accepted left result installs the
    second continuation while the right child takes its normal round. *)
Inductive action (Q K V:Type) :=
 | Emit (value:V) | Again (request:Q) | ForkJobs (saved:K)(left right:Q) | Blocked.
Arguments Emit {Q K V}. Arguments Again {Q K V}. Arguments ForkJobs {Q K V}. Arguments Blocked {Q K V}.
Inductive task (Q K V:Type) :=
 | Job (request:Q) | Returned (value:V)
 | Parallel (saved:K)(left right:task Q K V) | Await (saved:K)(left:V)(right:task Q K V).
Arguments Job {Q K V}. Arguments Returned {Q K V}. Arguments Parallel {Q K V}. Arguments Await {Q K V}.
Section Execution.
Context {Q K V:Type}(run:Q->action Q K V)(join:K->V->V->V).
Definition busy (t:task Q K V) := match t with Returned _=>False | _=>True end.
Definition advance q := match run q with
 | Emit v=>(Returned v,1) | Again u=>(Job u,1)
 | ForkJobs k l r=>(Parallel k (Job l) (Job r),1) | Blocked=>(Job q,0) end.
Fixpoint tick (t:task Q K V) : task Q K V*nat :=match t with
 | Job q=>advance q | Returned _=>(t,0)
 | Parallel k l r=>let '(v,j):=tick r in match l with
     | Returned p=>(Await k p v,1+j) | _=>let '(u,i):=tick l in (Parallel k u v,i+j) end
 | Await k p r=>match r with Returned v=>(Returned (join k p v),1)
     | _=>let '(u,i):=tick r in (Await k p u,i) end end.
Inductive finishes : task Q K V -> nat -> nat -> V -> Prop :=
 | stop p:finishes (Returned p) 0 0 p
 | fired t u d w n p:busy t -> tick t=(u,n) -> finishes u d w p -> finishes t (S d) (n+w) p.
Lemma emit_run q p : run q=Emit p -> finishes(Job q) 1 1 p.
Proof. intro H;eapply fired with(n:=1)(w:=0);[exact I|unfold advance;cbn [tick];unfold advance;now rewrite H|constructor]. Qed.
Lemma again_run q u d w p : run q=Again u -> finishes(Job u)d w p -> finishes(Job q)(S d)(S w)p.
Proof. intros H Go;eapply fired with(n:=1);[exact I|cbn [tick];unfold advance;now rewrite H|exact Go]. Qed.
Lemma await_busy k p r : busy r -> tick(Await k p r)=let '(u,w):=tick r in (Await k p u,w).
Proof. destruct r;cbn [busy];intuition congruence. Qed.
Lemma parallel_busy k l r : busy l ->
 tick(Parallel k l r)=let '(v,j):=tick r in let '(u,i):=tick l in (Parallel k u v,i+j).
Proof. destruct l;cbn [busy];intuition congruence. Qed.
Lemma await_run k p r d w q : finishes r d w q -> finishes (Await k p r) (S d) (w+1) (join k p q).
Proof.
  induction 1.
  - change(finishes (Await k p (Returned p0)) 1 (1+0) (join k p p0)).
    eapply fired;[exact I|reflexivity|constructor].
  - replace (n+w+1) with (n+(w+1)) by lia.
    eapply fired;[exact I|rewrite await_busy,H0 by exact H;reflexivity|exact IHfinishes].
Qed.
Lemma parallel_run k l r dl wl a : finishes l dl wl a ->
 forall dr wr b, finishes r dr wr b ->
 exists d,finishes (Parallel k l r) d (wl+wr+2) (join k a b) /\ d<=Nat.max dl dr+2.
Proof.
  intro L;revert r;induction L as [a|l l' dl wl kl a B T L IH];intros r dr wr b R.
  - destruct R as [b|r r' dr wr kr b Br Tr R].
    + exists 2;split;[|cbn;lia]. change (finishes (Parallel k (Returned a) (Returned b)) 2 (1+(0+1)) (join k a b)).
      eapply fired;[exact I|reflexivity|apply await_run;constructor].
    + exists (S (S dr));split;[|cbn;lia]. replace (0+(kr+wr)+2) with ((1+kr)+(wr+1)) by lia.
      eapply fired;[exact I|cbn [tick];rewrite Tr;reflexivity|now apply await_run].
  - destruct R as [b|r r' dr wr kr b Br Tr R].
    + destruct (IH (Returned b) 0 0 b (stop b)) as [d [D E]]. exists (S d);split;[|lia].
      replace (kl+wl+0+2) with ((kl+0)+(wl+0+2)) by lia.
      eapply fired;[exact I|rewrite parallel_busy,T by exact B;reflexivity|exact D].
    + destruct (IH r' dr wr b R) as [d [D E]]. exists (S d);split;[|lia].
      replace (kl+wl+(kr+wr)+2) with ((kl+kr)+(wl+wr+2)) by lia.
      eapply fired;[exact I|rewrite parallel_busy,T,Tr by exact B;reflexivity|exact D].
Qed.
Lemma fork_run q k l r dl wl dr wr a b :
 run q=ForkJobs k l r -> finishes(Job l) dl wl a -> finishes(Job r) dr wr b ->
 exists d, finishes(Job q) d (1+(wl+wr+2)) (join k a b) /\ d<=Nat.max dl dr+3.
Proof.
  intros F L R;destruct (parallel_run k L R) as [d [P D]];exists (S d);split;[|lia].
  eapply fired;[exact I|cbn [tick];unfold advance;now rewrite F|exact P].
Qed.
End Execution.

(** A closed piece of syntax has no exterior wire names. [agent_form] puts
    it under a symbol with explicit local arguments; the optional output
    wire is installed exactly once at the end of those arguments. *)
Inductive literal (S:Set):Set:=Atom (label:S)(fields:list(literal S)).
Arguments Atom {S}.
Fixpoint material {S A:Set} (x:literal S):term S A:=match x with Atom s xs=>node s(map material xs) end.
Record agent_form (S:Set) := Form { kind:S; stored:list(literal S) }.
Arguments Form {S}. Arguments kind {S}. Arguments stored {S}.
Definition agent {S A:Set} (form:agent_form S)(wires:list(term S A)) :=
  node (kind form) (map material (stored form)++wires).
Lemma sub_material {S A B:Set}(f:A->term S B) x:sub_term f (material x)=material x.
Proof.
  revert x;fix IH 1;intros [s xs];cbn [material sub_term];f_equal;rewrite map_map.
  induction xs;cbn;[reflexivity|];f_equal;[apply IH|exact IHxs].
Qed.
Lemma names_material {S A:Set} (x:literal S):RAMPortGraph.names(@material S A x)=[].
Proof. revert x;fix IH 1;intros [s xs];cbn [material RAMPortGraph.names].
  induction xs;cbn;[reflexivity|];rewrite IH,IHxs;reflexivity.
Qed.
Lemma sub_agent {S A B:Set}(f:A->term S B) form ws:
  sub_term f (agent form ws)=agent form (map(sub_term f)ws).
Proof. unfold agent;cbn;f_equal;rewrite map_app,map_map;f_equal;apply map_ext;apply sub_material. Qed.
Lemma names_agent {S A:Set} form (ws:list(term S A)):
  RAMPortGraph.names(agent form ws)=flat_map RAMPortGraph.names ws.
Proof. unfold agent;cbn;rewrite flat_map_app;induction(stored form);cbn;[reflexivity|].
  rewrite names_material;cbn;exact IHl.
Qed.

Definition stage {S A:Set}(pos:S->bool)(rules:S->S->option(graph@{Set Set Set Set} S nat))(g:graph S A) w h :=
  exists j,scan pos rules g w j /\ equivalent j h.
Lemma edge {S A:Set} pos rules (x y:term S A) h :
  encounter pos rules x y=Some h -> stage pos rules (equation x y) 1 h.
Proof. intro E;exists h;split;[apply interact,E|constructor]. Qed.
Lemma still {S A:Set} pos rules (x y:term S A) :
  encounter pos rules x y=None -> stage pos rules (equation x y) 0 (equation x y).
Proof. intro E;eexists;split;[apply skip,E|constructor]. Qed.

Section Ports.
Context {Q K V:Type} {S:Set} (pos:S->bool)(rules:S->S->option(graph@{Set Set Set Set} S nat)).
Variable (request:Q->literal S)(handle:Q->agent_form S)(result:V->literal S)
  (first:K->agent_form S)(second:K->V->agent_form S).
Fixpoint draw {A:Set} (t:task Q K V)(o:term S A):graph S A:=match t with
 |Job q=>equation(material(request q))(agent(handle q)[o])
 |Returned v=>equation(material(result v))o
 |Parallel k l r=>fresh(beside(draw l (agent(first k)[var None;raise o]))(draw r (var None)))
 |Await k v r=>draw r (agent(second k v)[o]) end.
Lemma wire_names {A:Set} t (o:term S A):free_names(draw t o)=RAMPortGraph.names o.
Proof.
  revert A o;induction t;intros A o;cbn [draw free_names];rewrite ?IHt,?IHt1,?IHt2,?names_material,?names_agent;cbn [flat_map List.app];rewrite ?app_nil_r;try reflexivity.
  rewrite ?names_agent;cbn [flat_map RAMPortGraph.names List.app];rewrite ?app_nil_r,wires_raised.
  change(unbind((None::map Some(RAMPortGraph.names o))++[None])=RAMPortGraph.names o).
  rewrite unbind_app;cbn [unbind flat_map List.app];change(unbind(map Some(RAMPortGraph.names o))++[]=RAMPortGraph.names o).
  now rewrite slots_raised,app_nil_r.
Qed.
Lemma sub_draw {A B:Set}(f:A->term S B)t o:sub_graph f(draw t o)=draw t (sub_term f o).
Proof.
  revert A B f o;induction t;intros A B f o;cbn [draw sub_graph];rewrite ?sub_material,?sub_agent,?IHt,?IHt1,?IHt2;try reflexivity.
  - cbn [map];rewrite sub_agent;cbn [map sub_term up];now rewrite raised.
  - now rewrite sub_agent.
Qed.
Definition outlet {A:Set}(t:task Q K V)(o:term S A):=match t with Returned _=>root_names o|_=>[]end.
Lemma outlet_node {A:Set} t s (xs:list(term S A)):outlet t (node s xs)=[].
Proof. destruct t;reflexivity. Qed.
Lemma outlet_wire {A:Set} t:unbind(outlet t (@var S (option A)None))=[].
Proof. destruct t;reflexivity. Qed.
Lemma outlet_once {A:Set} t:occurrences(outlet t (@var S (option A)None))<=1.
Proof. destruct t;cbn;lia. Qed.
Lemma material_agent {A:Set} x:root_names(@material S A x)=[]. Proof. destruct x;reflexivity. Qed.
Lemma interface {A:Set} t (o:term S A):root_wires(draw t o)=outlet t o.
Proof. revert A o;induction t;intros A o;cbn [draw root_wires root_names outlet];rewrite ?material_agent,?IHt,?IHt1,?IHt2,?outlet_node;try reflexivity.
  - unfold agent;rewrite outlet_node;apply outlet_wire.
  - apply outlet_node.
Qed.
Lemma visible {A:Set} t (o:term S A):exposed(draw t o).
Proof. revert A o;induction t;intros A o;cbn [draw exposed];auto.
  split;[split;auto|];cbn [root_wires];rewrite !interface;unfold agent;rewrite !outlet_node;apply outlet_once.
Qed.
Lemma coupled {A:Set} t (v:term S A):
  equivalent (fresh(beside(equation(var None)(raise v))(draw t (var None)))) (draw t v).
Proof. eapply across;[apply forward;rewrite wire_names;reflexivity|];rewrite sub_draw;constructor. Qed.
Context (run:Q->action Q K V)(join:K->V->V->V).
Hypothesis entered : forall (A:Set) q (o:term S A),let '(u,w):=advance run q in
  stage pos rules (draw (Job q)o) w (draw u o).
Hypothesis left_done:forall (A:Set) k v (r o:term S A),
  encounter pos rules (material(result v))(agent(first k)[r;o])=Some(equation r (agent(second k v)[o])).
Hypothesis joined:forall (A:Set) k p v (o:term S A),
  encounter pos rules (material(result v))(agent(second k p)[o])=Some(draw(Returned(join k p v))o).
Lemma fork_stage {A:Set}(g h p q:graph S (option A)) i j:
 stage pos rules g i p -> stage pos rules h j q ->
 stage pos rules (fresh(beside g h))(i+j)(fresh(beside p q)).
Proof. intros [x [X Q1]][y [Y R]];exists(fresh(beside x y));split;
 [apply inside,independent;assumption|apply under_wire,components;assumption]. Qed.
Lemma maximal t : forall(A:Set)(o:term S A),(busy t \/ exists i,o=var i)->
 let '(u,w):=tick run join t in stage pos rules (draw t o) w (draw u o).
Proof.
 induction t as [q|v|k l L r R|k p r R];intros A o B.
 - apply entered.
 - destruct B as [[]|[i ->]];apply still;destruct(result v);reflexivity.
 - specialize (R (option A)(var None)(or_intror(ex_intro _ None eq_refl))).
   destruct l as [q|v|x l l'|x p l].
   2:{ cbn [tick];destruct (tick run join r) as [r' w]. cbn [draw].
     destruct (@fork_stage A _ _ _ _ 1 w (@edge S (option A) pos rules _ _ _ (left_done k v (var None)(raise o))) R) as [g [M E]].
     exists g;split;[exact M|]. eapply across;[exact E|].
     replace (agent (second k v) [raise o]) with (raise(agent(second k v)[o])) by (unfold raise;rewrite sub_agent;reflexivity).
     apply coupled. }
   all: rewrite parallel_busy by exact I;specialize(L (option A)(agent(first k)[var None;raise o])(or_introl I));
     destruct (tick run join r),(tick run join _);apply fork_stage;assumption.
 - destruct r as [q|v|k' l r|k' v r];[|apply edge,joined| |].
   all: rewrite await_busy by exact I;specialize(R A (agent(second k p)[o])(or_introl I));destruct(tick run join _);exact R.
Qed.
Theorem port_trace {A:Set} t d w x (o:term S A):finishes run join t d w x ->
 RAMPortTrace.path pos rules (draw t o) d w (draw(Returned x)o).
Proof.
 induction 1 as [x|t u d w k x B T _ IH];[constructor|].
 pose proof (@maximal t A o (or_introl B)) as M;rewrite T in M;destruct M as [g [Scan E]].
 eapply step;[eapply sweep;[constructor|apply visible|exact Scan|exact E]|exact IH].
Qed.
End Ports.
