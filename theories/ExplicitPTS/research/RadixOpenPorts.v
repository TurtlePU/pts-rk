From PTSrk.ExplicitPTS.research Require RadixGuarded.
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortExposure.
From PTSrk.ExplicitPTS.research Require Import RadixReplyTraversal.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.

(** A traversal can run in a larger table with a live continuation. Until
    the traversal returns, the continuation has no exposed principal pair. *)
Section Host.
Context {S T:Set}(i:S->T)(ps:S->bool)(pt:T->bool)
(st:S->S->option(graph@{Set Set Set Set} S nat))(tt:T->T->option(graph@{Set Set Set Set} T nat)).
Hypotheses (polar:forall s,pt(i s)=ps s)(rules:forall p n,tt(i p)(i n)=option_map(place i)(st p n)).
Fixpoint lit (v:literal S):literal T := match v with Atom s xs=>Atom (i s) (map lit xs) end.
Lemma lit_term {A:Set} x : rename i (@material S A x)=material(lit x).
Proof. revert x;fix IH 1;intros [s xs];cbn [lit material rename];f_equal;rewrite !map_map.
 induction xs;cbn;[reflexivity|f_equal;auto]. Qed.
Definition form (a:agent_form S):agent_form T:=Form (i(kind a))(map lit (stored a)).
Lemma form_term {A:Set} a (xs:list(term S A)) : rename i (agent a xs)=agent (form a) (map (rename i) xs).
Proof. unfold form,agent;cbn [kind stored rename];rewrite map_app,!map_map;f_equal;f_equal;apply map_ext;apply lit_term. Qed.
Context {Q K V:Type}(data:Q->literal S)(handle:Q->agent_form S)(ret:V->literal S)
(first:K->agent_form S)(second:K->V->agent_form S).
Local Abbreviation original := (draw data handle ret first second).
Local Abbreviation host := (draw (fun q=>lit(data q)) (fun q=>form(handle q))
 (fun v=>lit(ret v)) (fun k=>form(first k)) (fun k v=>form(second k v))).
Lemma drawing {A:Set} t (o:term S A) : place i (original t o)=host t (rename i o).
Proof. revert A o;induction t;intros A o;cbn [draw place];rewrite ?IHt,?IHt1,?IHt2,?lit_term,?form_term;
 cbn [map rename];rewrite ?raise_port;reflexivity. Qed.
Context (run:Q->action Q K V)(join:K->V->V->V).
Hypothesis entered : forall (A:Set) q (o:term S A),let '(u,w):=advance run q in
 stage ps st (original(Job q)o) w (original u o).
Hypothesis left_done:forall (A:Set) k v (r o:term S A),
 encounter ps st (material(ret v))(agent(first k)[r;o])=Some(equation r (agent(second k v)[o])).
Hypothesis joined:forall (A:Set) k v z (o:term S A),
 encounter ps st (material(ret z))(agent(second k v)[o])=Some(original(Returned(join k v z))o).
Definition link_wire {A:Set} t (o:term T A):=fresh(beside(equation(var None)(raise o))
 (place i (original t (var None)))).
Lemma attach_wire {A:Set} t (o:term T A):equivalent(link_wire t o)(host t o).
Proof. unfold link_wire;rewrite drawing;apply coupled. Qed.
Lemma installed_tick {A:Set} t u w (o:term T A):busy t -> tick run join t=(u,w) ->
 round pt tt (host t o) w (host u o).
Proof.
 intros Active Tick.
 pose proof (@maximal Q K V S ps st data handle ret first second run join entered left_done joined t (option A)
   (var None) (or_introl Active)) as M;rewrite Tick in M;destruct M as [g [Scan E]].
 eapply sweep;[apply back,attach_wire| | |eapply across;[|apply attach_wire]].
 - unfold link_wire;split;[split;[exact I|apply RAMPortInjection.visible,RadixReplyTraversal.visible]|].
   cbn [root_wires root_names];rewrite visible_roots,interface.
   assert (N:outlet t (@var S (option A) None)=[]) by (destruct t;cbn [busy] in Active;tauto || reflexivity).
   rewrite N,app_nil_r,roots_raised. change (Datatypes.S(occurrences(map Some(root_names o)))<=1).
   rewrite none_raised;lia.
 - apply inside;apply independent with (i:=0)(j:=w);[apply skip;reflexivity|].
   eapply (available i ps pt st tt);eassumption.
 - apply under_wire,components;[constructor|apply equivalence,E].
Qed.
Theorem installed {A:Set} t d w x (o:term T A):finishes run join t d w x ->
 RAMPortTrace.path pt tt (host t o) d w (host(Returned x)o).
Proof. induction 1;[constructor|]. eapply RAMPortTrace.step;[eapply installed_tick;eassumption|assumption]. Qed.
Theorem protected_run {A:Set} t d w x (o:term T A):finishes run join t d w x ->
 RadixScatterNextParallel.trail pt tt (host t o) d w (host(Returned x)o).
Proof.
 intro R.
 pose proof (@RadixGuarded.traversal _ _ _ _ ps st data handle ret first second run join
   entered left_done joined unit t d w x (var Datatypes.tt) R) as H.
 pose proof (@RadixGuarded.install _ _ i ps pt st tt polar rules unit A (fun _=>o) _ _ _ _ H) as G.
 unfold RAMPortGraft.graft in G;rewrite !drawing,!sub_draw in G;exact G.
Qed.
End Host.
