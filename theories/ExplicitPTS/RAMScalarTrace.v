From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetControl PRAMGeneratorMachine
 RAMScalarKernel RAMScalarLocality RAMScalarRules.
Import ListNotations.
Definition safe s:=match s with
 |compute k (Done xs)=>reply_shape k xs|compute _ _=>True
 |count_bits x _|RAMScalarKernel.expand x _|RAMScalarKernel.down x _=>bit_head x|_=>True end.
Inductive safe_path:RAMScalarKernel.state->RAMScalarKernel.state->Prop:=
|stay s:safe_path s s
|advance s t z w:safe s->RAMScalarKernel.inspect s=None->next s=(t,w)->safe_path t z->safe_path s z.
Lemma then_go s t:safe_path s t->forall z,safe_path t z->safe_path s z.
Proof. induction 1;intros;eauto using safe_path. Qed.
Lemma one_step s t:safe s->RAMScalarKernel.inspect s=None->next s=(t,1)->safe_path s t.
Proof. eauto using advance,stay. Qed.
Lemma job_return k t d v xs:trace t d v xs->reply_shape k xs->safe_path(compute k t)(ready k xs).
Proof.
 induction 1 as [xs|t q d v w xs Live Tick Go IH];intro R;[apply one_step;auto|].
 eapply advance with(t:=compute k q)(w:=w);[destruct t;try exact I;exfalso;eapply Live;reflexivity|reflexivity| |auto].
 destruct t;try(exfalso;eapply Live;reflexivity);cbn [next];rewrite Tick;reflexivity.
Qed.

(** A scalar tick physically fires either an inner parallel arithmetic
    contraction, or the single-principal-port rule table. *)
Inductive resolved:RAMScalarKernel.state->nat->nat->RAMScalarKernel.state->Prop:=
|inside k t q w:(forall xs,t<>Done xs)->NetControl.tick t=(q,w)->resolved(compute k t) 1 w (compute k q)
|outside s t x y n:at_host s=Some x->RAMScalarRules.path x n y->project t=Some y->next s=(t,1)->resolved s n n t.
Inductive execution:RAMScalarKernel.state->nat->nat->RAMScalarKernel.state->Prop:=
|at_rest s:execution s 0 0 s
|continue s t z n v d w:resolved s n v t->execution t d w z->execution s (n+d) (v+w) z.
Lemma host_cost s g t:outer_shape s->at_host s=Some g->
 (match s with RAMScalarKernel.expand x _|RAMScalarKernel.down x _=>bit_head x|_=>True end)->
 next s=(t,1)->exists n v,resolved s n v t /\ n<=3 /\v<=3*1.
Proof.
 intros O A Word Tick;destruct(host_exact _ _ O A Word)as [n [h [Run [N T]]]];rewrite Tick in T;
 exists n,n;split;[eapply outside;eassumption|lia].
Qed.
Lemma inner_cost k t q w:(forall xs,t<>Done xs)->next(compute k t)=(q,w)->
 exists n v,resolved(compute k t)n v q /\ n<=3 /\v<=3*w.
Proof.
 intros Live T;destruct(NetControl.tick t)as [r v]eqn:R.
 assert(E:next(compute k t)=(compute k r,v)).
 { destruct t;try(exfalso;eapply Live;reflexivity);cbn [next];rewrite R;reflexivity. }
 rewrite E in T;inversion T;subst;exists 1,w;split;[apply inside;assumption|lia].
Qed.
Lemma resolution s t w:safe s->RAMScalarKernel.inspect s=None->next s=(t,w)->
 exists n v,resolved s n v t /\n<=3 /\v<=3*w.
Proof.
 intros S L N;destruct s as [out|a total|a back|a st|a st|k job];try discriminate.
 - destruct a;try contradiction;inversion N;subst;eapply host_cost;first [exact I|reflexivity].
 - destruct a;try contradiction;inversion N;subst;eapply host_cost;first [exact I|reflexivity].
 - destruct a;try contradiction;inversion N;subst;eapply host_cost;first [exact I|reflexivity].
 - destruct st;inversion N;subst;eapply host_cost;first [exact I|reflexivity].
 - destruct job;try(eapply inner_cost;[discriminate|exact N]);inversion N;subst;eapply host_cost;first [exact S|exact I|reflexivity].
Qed.
Lemma realizes s z:safe_path s (RAMScalarKernel.out z)->forall d v,RAMScalarKernel.path s d v (RAMScalarKernel.out z)->
 exists e w,execution s e w (RAMScalarKernel.out z) /\e<=3*d /\w<=3*v.
Proof.
 intro R;remember (RAMScalarKernel.out z) as endp;induction R as [s|s t endp w Safe Open T Rem IH];intros d v P.
 - subst;inversion P;subst;try discriminate;exists 0,0;split;[constructor|lia].
 - subst endp;inversion P;subst;try discriminate.
   destruct(resolution _ _ _ Safe Open T) as [j [a [Step [J A]]]].
   rewrite T in H0;injection H0 as <- <-.
   match goal with Q:RAMScalarKernel.path ?t ?d ?v _|-_=>
    destruct (IH eq_refl d v Q) as [e [u [Path [E U]]]] end.
   exists(j+e),(a+u);split;[eapply continue;eassumption|lia].
Qed.
