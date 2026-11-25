(** A classifier is exposed at one distinguished spine. Arguments and code
    stored in environments are ordinary original syntax. A pending product
    elimination is consumed only when the ordinary function spine is empty. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import AbstractRewriting Syntax Context Reduction.
From PTSrk.NormalizationComplexity Require Import Bounds.
Module ClassifierProbeMachine.
Import ListNotations.
Inductive closure (n:nat) : Type :=
| free : Fin n->closure n
| pack {k} : Ctx nat k->Term nat k->(Fin k->closure n)->closure n.
Arguments free {n} _.
Arguments pack {n k} _ _ _.
Fixpoint read {n} (c:closure n):Term nat n:=
 match c with free i=>var i|pack G t e=>replace (fun i=>read (e i)) t end.
Record state n:=State {focus:closure n; pending:list (closure n); probes:list (closure n)}.
Arguments State {n} _ _ _.
Arguments focus {n} _.
Arguments pending {n} _.
Arguments probes {n} _.
Fixpoint apps {n} (t:Term nat n) (l:list (Term nat n)):Term nat n:=
 match l with nil=>t|u::s=>apps (app t u) s end.
Definition display {n} (s:state n):=apps (read (focus s)) (map read (pending s)).
Definition arguments {n} (s:state n):=map read (probes s).
Inductive admin {n}:state n->state n->Prop:=
| lookup {k} (G:Ctx nat k) i e s q:admin (State (pack G (var i) e) s q) (State (e i) s q)
| push {k} (G:Ctx nat k) f u e s q:admin (State (pack G (app f u) e) s q) (State (pack G f e) (pack G u e::s) q).
Inductive compute {n}:state n->state n->Prop:=
| contract {k} (G:Ctx nat k) A b e x s q:compute (State (pack G (lam A b) e) (x::s) q)
    (State (pack (G&A) b (fin_match x e)) s q)
| project {k} (G:Ctx nat k) A B e x q:compute (State (pack G (Π A B) e) nil (x::q))
    (State (pack (G&A) B (fin_match x e)) nil q).
Definition step {n} (s t:state n):=admin s t \/ compute s t.
Definition trace {n}:=RTC (@step n).
Definition external {n} (t:Term nat n) (q:list (Term nat n)) (u:Term nat n) r:=
 (Reduction.step nat n t u /\ q=r) \/ exists A B x, t=Π A B /\ q=x::r /\ u=subst B x.
Lemma read_cons n k (e:Fin k->closure n) x i:
 read (fin_match x e i)=fin_match (read x) (fun a=>read (e a)) i.
Proof. dependent elimination i;reflexivity. Qed.
Lemma instantiate n k (e:Fin k->closure n) x (b:Term nat (S k)):
 subst (replace (transpose (fun i=>read (e i))) b) (read x)=replace (fun i=>read (fin_match x e i)) b.
Proof. unfold subst;rewrite replace_replace;apply replace_ext;intro i;rewrite read_cons;dependent elimination i;[reflexivity|].
 cbn [transpose fin_match];unfold shift;rewrite replace_rename;apply replace_var. Qed.
Lemma under_spine n t u l:Reduction.step nat n t u->Reduction.step nat n (apps t l) (apps u l).
Proof. revert t u;induction l;intros t u H;[exact H|cbn;apply IHl,step_app_left;exact H]. Qed.
Theorem sound n (s t:state n):step s t->(display s=display t /\ arguments s=arguments t) \/ external (display s) (arguments s) (display t) (arguments t).
Proof.
 intros [H|H];[destruct H;left;split;reflexivity|destruct H;right;unfold display,arguments;cbn [focus pending probes map apps read replace]].
 - left;split;[apply under_spine;rewrite <-instantiate;apply step_beta|reflexivity].
 - right;eexists _,_,_;repeat split;apply eq_sym,instantiate.
Qed.
Fixpoint fin_sum k:(Fin k->nat)->nat:=match k return (Fin k->nat)->nat with
 |0=>fun _=>0|S j=>fun f=>f fzero+fin_sum j (fun i=>f (fsucc i)) end.
Lemma in_sum k (f:Fin k->nat) i:f i<=fin_sum k f.
Proof. revert f;induction i;intro f;cbn [fin_sum];[lia|pose proof (IHi (fun j=>f (fsucc j)));lia]. Qed.
Fixpoint weight {n} (c:closure n):nat:=match c with
 |free _=>1|@pack _ k _ t e=>S (nodes t+fin_sum k (fun i=>weight (e i))) end.
Theorem admin_decreases n (s t:state n):admin s t->weight (focus t)<weight (focus s).
Proof. intros H;destruct H;cbn [focus weight nodes];[pose proof (in_sum _ (fun j=>weight (e j)) i);lia|lia]. Qed.
Theorem probes_monotone n (s t:state n):trace s t->exists prefix,probes s=prefix++probes t.
Proof. intro H;induction H as [s|s t u K P [l IH]];[exists nil;reflexivity|].
 destruct K as [K|K];destruct K;cbn [probes] in *;try (exists l;exact IH).
 exists (x::l);cbn;rewrite IH;reflexivity.
Qed.
(** A literal source occurrence retains its original context under all
    administrative traversals and both kinds of computation. *)
Section Origin.
Variable origin:forall k,Ctx nat k->Term nat k->Prop.
Hypothesis app_left:forall k (G:Ctx nat k) f u,origin k G (app f u)->origin k G f.
Hypothesis app_right:forall k (G:Ctx nat k) f u,origin k G (app f u)->origin k G u.
Hypothesis lambda_body:forall k (G:Ctx nat k) A b,origin k G (lam A b)->origin (S k) (G&A) b.
Hypothesis product_body:forall k (G:Ctx nat k) A B,origin k G (Π A B)->origin (S k) (G&A) B.
Fixpoint valid {n} (c:closure n):Prop:=match c with free _=>True|@pack _ k G t e=>origin k G t /\ forall i,valid (e i) end.
Definition roots {n} (s:state n):=valid (focus s)/\Forall valid (pending s)/\Forall valid (probes s).
Lemma advance n (s t:state n):step s t->roots s->roots t.
Proof.
 intros [K|K] H;destruct K;unfold roots in *;cbn [focus pending probes valid] in *.
 - destruct H as [[_ E] [P Q]];auto.
 - destruct H as [[F E] [P Q]];split;[split;[eapply app_left;exact F|exact E]|split;[constructor;[split;[eapply app_right;exact F|exact E]|exact P]|exact Q]].
 - destruct H as [[F E] [P Q]];inversion P;subst;repeat split;try assumption;[eapply lambda_body;exact F|intro i;dependent elimination i;cbn [fin_match];auto].
 - destruct H as [[F E] [P Q]];inversion Q;subst;repeat split;try assumption;[eapply product_body;exact F|intro i;dependent elimination i;cbn [fin_match];auto].
Qed.
Theorem entered n (s t:state n):trace s t->roots s->roots t.
Proof. intro H;induction H;[auto|intro start;apply IHRTC;eapply advance;eassumption]. Qed.
End Origin.
End ClassifierProbeMachine.
Print Assumptions ClassifierProbeMachine.sound.
Print Assumptions ClassifierProbeMachine.admin_decreases.
Print Assumptions ClassifierProbeMachine.entered.
