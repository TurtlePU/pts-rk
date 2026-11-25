(** Every finite sequence of original weak-head observations and explicit
    product eliminations can be followed at the literal source occurrences. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Arith.Wf_nat Lia.
From PTSrk Require Import AbstractRewriting Syntax Context.
From Interpretation_of_R Require Import DirectREval.
From PTSrk.SelfConsistency Require Import ClassifierProbeMachine StandardReductionSteps
  PositiveNormalizationEvaluation PositiveNormalizationCertificates.
Module ClassifierProbeReplay.
Import ClassifierProbeMachine.ClassifierProbeMachine.
Definition view {n} (s:state n):=(display s,arguments s).
Definition observe {n} (p q:Term nat n*list (Term nat n)):Prop:=
 (RkEval.head_step (fst p)=Some (fst q) /\ snd p=snd q) \/
 exists A B x, fst p=Π A B /\ snd p=x::snd q /\ fst q=subst B x.
Definition stable {n} (c:closure n):=match c with
 |free _=>True|pack _ t _=>match t with app _ _|var _=>False|_=>True end end.
Theorem expose n (s:state n):exists t,trace s t /\ view s=view t /\ stable (focus t).
Proof.
 remember (weight (focus s)) as w eqn:W;revert s W;induction w using lt_wf_ind;intros [c l q] W.
 assert (run:forall t,admin (State c l q) t->exists u,trace (State c l q) u /\ view (State c l q)=view u /\ stable (focus u)).
 { intros t E;destruct (H (weight (focus t)) ltac:(subst;exact (admin_decreases _ _ _ E)) t eq_refl) as [u [P [V U]]].
   exists u;split;[eapply rtc_step;[left;exact E|exact P]|];destruct E;exact (conj V U). }
 destruct c as [i|k G t e];[eexists;split;[constructor|split;[reflexivity|exact I]]|].
 destruct t;try (eexists;split;[constructor|split;[reflexivity|exact I]]);eapply run;constructor.
Qed.
Lemma apps_move n (t u:Term nat n) l:RkEval.head_step t=Some u ->
 RkEval.head_step (apps t l)=Some (apps u l).
Proof. revert t u;induction l;intros;[assumption|cbn [apps];apply IHl,StandardReductionSteps.head_step_application;assumption]. Qed.
Lemma inert_spine n (t:Term nat n) l:(forall A b,t<>lam A b)->RkEval.head_step t=None->
 RkEval.head_step (apps t l)=None.
Proof. revert t;induction l;intros t NL E;[exact E|cbn [apps];apply IHl;[discriminate|]].
 destruct t;cbn [RkEval.head_step] in *;try reflexivity;[exfalso;eapply NL;reflexivity|rewrite E;reflexivity].
Qed.
Lemma nonproduct_spine n (t:Term nat n) l:(forall A b,t<>Π A b)->forall A b,apps t l<>Π A b.
Proof. revert t;induction l;intros;[auto|apply IHl;discriminate]. Qed.
Lemma nonempty_product n (t:Term nat n) x l A B:apps t (x::l)<>Π A B.
Proof. cbn [apps];apply nonproduct_spine;discriminate. Qed.
Lemma stable_head n (s:state n) u : stable (focus s)->RkEval.head_step (display s)=Some u->
 exists t,compute s t /\ view t=(u,arguments s).
Proof.
 destruct s as [c l q];destruct c as [i|k G t e];cbn [focus stable];unfold display;cbn [focus pending read];intros St E.
 - rewrite inert_spine in E;[discriminate|discriminate|reflexivity].
 - destruct t;try contradiction;cbn [replace] in E.
   all:try (rewrite inert_spine in E;[discriminate|discriminate|reflexivity]).
   destruct l as [|x l];[discriminate|].
   cbn [map apps] in E.
   pose proof (apps_move _ _ _ (map read l) (@eq_refl _ (RkEval.head_step (app (lam (replace (fun i=>read (e i)) t1)
        (replace (transpose (fun i=>read (e i))) t2)) (read x))))) as K.
   rewrite K in E;injection E as <-.
   eexists;split;[apply contract|];unfold view,display,arguments;cbn [focus pending probes map read];rewrite instantiate;reflexivity.
Qed.
Lemma stable_product n (s:state n) A B x q : stable (focus s)->display s=Π A B->arguments s=x::q->
 exists t,compute s t /\ view t=(subst B x,q).
Proof.
 destruct s as [c l p];unfold display,arguments;cbn [focus pending probes]. destruct l as [|y l].
 2: intros _ E;exfalso;eapply nonempty_product;exact E.
 cbn [map apps];destruct c as [i|k G t e];cbn [read stable];[discriminate 2|].
 destruct t;cbn [replace];try contradiction;try discriminate 2;intros _ E;injection E as <- <-.
 destruct p;[discriminate|];cbn [map];intro E;injection E as <- <-.
 eexists;split;[apply project|];unfold view,display,arguments;cbn [focus pending probes map apps read];rewrite instantiate;reflexivity.
Qed.
Theorem replay_one n (s:state n) p : observe (view s) p->exists t,trace s t /\ view t=p.
Proof.
 destruct (expose _ s) as [v [P [V K]]];rewrite V;destruct p as [u q];unfold observe,view;cbn [fst snd].
 intros [[E R]|[A [B [x [E [R ->]]]]]].
 - destruct (stable_head _ v _ K E) as [t [C W]];exists t;split;[eapply rtc_trans;[exact P|apply rtc_in;right;exact C]|rewrite R in W;exact W].
 - destruct (stable_product _ v _ _ _ _ K E R) as [t [C W]];exists t;split;[eapply rtc_trans;[exact P|apply rtc_in;right;exact C]|exact W].
Qed.
Theorem replay n p q (H:RTC (@observe n) p q):forall s,view s=p->exists t,trace s t /\ view t=q.
Proof.
 induction H as [p|p v q E P IH];intros s V;[exists s;split;[constructor|assumption]|].
 rewrite <-V in E;destruct (replay_one _ _ _ E) as [u [M U]],(IH u U) as [t [R T]].
 exists t;split;[eapply rtc_trans;eassumption|exact T].
Qed.
End ClassifierProbeReplay.
Print Assumptions ClassifierProbeReplay.expose.
Print Assumptions ClassifierProbeReplay.replay.
