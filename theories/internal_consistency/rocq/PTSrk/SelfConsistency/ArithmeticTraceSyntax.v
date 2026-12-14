(** Positive arithmetic trace formulas. Existential witnesses are unbounded in
    the functional specification; flattening bounds every witness by its extra
    parameter. Universal scans are bounded by a variable already in scope. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticTermGraphs.
Module ArithmeticTraceSyntax.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ArithmeticTermGraphs.ArithmeticTermGraphs.
Inductive trace_formula:=
 |TEq:term->term->trace_formula|TLe:term->term->trace_formula|TFalse:trace_formula
 |TAnd:trace_formula->trace_formula->trace_formula
 |TOr:trace_formula->trace_formula->trace_formula
 |TAll:nat->trace_formula->trace_formula|TEx:trace_formula->trace_formula.
Fixpoint functional A:formula:=match A with
 |TEq s t=>Eq s t|TLe s t=>Le s t|TFalse=>Bot
 |TAnd A B=>And(functional A)(functional B)|TOr A B=>Or(functional A)(functional B)
 |TAll b A=>BAll(Var b)(functional A)|TEx A=>Ex(functional A)end.
Definition flatten_atom rel w rho s t:=
 PEx w(PEx(S w)(PAnd(graph(S(S w))(fun i=>S(S(rho i)))s 1)
  (PAnd(graph(S(S w))(fun i=>S(S(rho i)))t 0)(Atom(rel 1 0))))).
Fixpoint flatten w rho A:pformula:=match A with
 |TEq s t=>flatten_atom PEq w rho s t
 |TLe s t=>flatten_atom PLe w rho s t|TFalse=>PBot
 |TAnd A B=>PAnd(flatten w rho A)(flatten w rho B)
 |TOr A B=>POr(flatten w rho A)(flatten w rho B)
 |TAll b A=>PAll(rho b)(flatten(S w)(lift_rename rho)A)
 |TEx A=>PEx w(flatten(S w)(lift_rename rho)A)end.

Fixpoint realized W v A:Prop:=match A with
 |TEq s t=>cap v s<=W /\ cap v t<=W /\ term_value v s=term_value v t
 |TLe s t=>cap v s<=W /\ cap v t<=W /\ term_value v s<=term_value v t
 |TFalse=>False
 |TAnd A B=>realized W v A /\ realized W v B
 |TOr A B=>realized W v A \/ realized W v B
 |TAll b A=>forall x,x<=v b->realized W(extend x v)A
 |TEx A=>exists x,x<=W /\ realized W(extend x v)A end.
Lemma realized_mono A:forall W V v,W<=V->realized W v A->realized V v A.
Proof.
 induction A;intros W V v HW H;cbn [realized] in *;try tauto;try lia.
 - destruct H;split;[eapply IHA1|eapply IHA2];eauto.
 - destruct H;[left;eapply IHA1|right;eapply IHA2];eauto.
 - intros x Hx;eapply IHA;[exact HW|apply H,Hx].
 - destruct H as[x[Hx H]];exists x;split;[lia|eapply IHA;eauto].
Qed.
Lemma finite_bound(P:nat->nat->Prop)n:
 (forall W V x,W<=V->P W x->P V x)->
 (forall x,x<=n->exists W,P W x)->exists W,forall x,x<=n->P W x.
Proof.
 intros HM H;induction n as[|n IH].
 - destruct(H 0 ltac:(lia))as[W HW];exists W;intros x Hx;replace x with 0 by lia;exact HW.
 - destruct(IH ltac:(intros x Hx;apply H;lia))as[W HW].
   destruct(H(S n)ltac:(lia))as[V HV];exists(Nat.max W V);intros x Hx.
   destruct(Nat.eq_dec x(S n))as[->|HN];[eapply HM;[apply Nat.le_max_r|exact HV]|
     eapply HM;[apply Nat.le_max_l|apply HW;lia]].
Qed.
Theorem realization_complete A:forall v,holds v(functional A)->exists W,realized W v A.
Proof.
 induction A;intros v H;cbn [functional holds BAll term_value shift_term rename_term realized] in *.
 - exists(Nat.max(cap v t)(cap v t0));repeat split;try lia;exact H.
 - exists(Nat.max(cap v t)(cap v t0));repeat split;try lia;exact H.
 - contradiction.
 - destruct H as[HA HB];destruct(IHA1 v HA)as[W HW];destruct(IHA2 v HB)as[V HV].
   exists(Nat.max W V);split;[eapply realized_mono;[apply Nat.le_max_l|exact HW]|
     eapply realized_mono;[apply Nat.le_max_r|exact HV]].
 - destruct H as[HA|HB];[destruct(IHA1 v HA)as[W HW];exists W;left|
     destruct(IHA2 v HB)as[W HW];exists W;right];assumption.
 - apply(finite_bound(fun W x=>realized W(extend x v)A)(v n));
     [intros; eapply realized_mono;eauto|intros x Hx;apply IHA,H,Hx].
 - destruct H as[x H];destruct(IHA(extend x v)H)as[W HW];exists(Nat.max x W).
   exists x;split;[apply Nat.le_max_l|eapply realized_mono;[apply Nat.le_max_r|exact HW]].
Qed.
Lemma cap_ext t:forall v e,(forall i,v i=e i)->cap v t=cap e t.
Proof.
 induction t;intros v e E;cbn [cap];rewrite ?(term_ext _ v e E);
 f_equal;auto;f_equal;auto.
Qed.
Lemma graph_realized t W v w rho z e:
 e w=W->(forall i,e(rho i)=v i)->cap v t<=W->term_value v t=e z->
 holds e(embed(graph w rho t z)).
Proof.
 intros EW EV HC HE;apply graph_complete.
 - rewrite(cap_ext _ _ v EV),EW;exact HC.
 - rewrite(term_ext _ _ v EV);exact HE.
Qed.
Theorem flatten_realized A:forall W v w rho e,
 e w=W->(forall i,e(rho i)=v i)->realized W v A->holds e(embed(flatten w rho A)).
Proof.
 induction A;intros W v w rho e EW EV H;
 cbn [realized flatten flatten_atom embed BEx BAll holds embed_atom term_value shift_term rename_term extend] in *.
 - destruct H as[HS[HT HE]].
   exists(term_value v t);split;[rewrite EW;pose proof(value_below_cap t v);lia|].
   exists(term_value v t0);split;[cbn [extend term_value];rewrite EW;pose proof(value_below_cap t0 v);lia|].
   split;[eapply(graph_realized t W v);[exact EW|exact EV|exact HS|reflexivity]|].
   split;[eapply(graph_realized t0 W v);[exact EW|exact EV|exact HT|reflexivity]|exact HE].
 - destruct H as[HS[HT HE]].
   exists(term_value v t);split;[rewrite EW;pose proof(value_below_cap t v);lia|].
   exists(term_value v t0);split;[cbn [extend term_value];rewrite EW;pose proof(value_below_cap t0 v);lia|].
   split;[eapply(graph_realized t W v);[exact EW|exact EV|exact HS|reflexivity]|].
   split;[eapply(graph_realized t0 W v);[exact EW|exact EV|exact HT|reflexivity]|exact HE].
 - contradiction.
 - destruct H;split;[eapply IHA1|eapply IHA2];eauto.
 - destruct H;[left;eapply IHA1|right;eapply IHA2];eauto.
 - intros x Hx;eapply(IHA W(extend x v));[exact EW|intros[|i];cbn [lift_rename extend];auto|apply H;rewrite <-EV;exact Hx].
 - destruct H as[x[Hx H]];exists x;split;[rewrite EW;exact Hx|].
   eapply(IHA W(extend x v));[exact EW|intros[|i];cbn [lift_rename extend];auto|exact H].
Qed.
End ArithmeticTraceSyntax.
Print Assumptions ArithmeticTraceSyntax.realization_complete.
Print Assumptions ArithmeticTraceSyntax.flatten_realized.
