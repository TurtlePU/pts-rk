From Stdlib Require Import List PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax Context.
From PTSrk.ExplicitPTS Require TheoremFile CompactRefinement.
From PTSrk.MM0Compiler.Explicit Require StockPlan StockRelease ConversionWire.
Import ListNotations.
Local Abbreviation abs := CompactRefinement.absolute.
Definition bank := nat->option nat.
Record ram := Ram { top:nat; output:list ConversionWire.entry; tags:bank; saved:bank }.
Definition clean : bank := fun _=>None.
Definition start:=Ram 0 [] clean clean.
Definition push e s := Ram (S (top s)) (e::output s) (tags s) (saved s).
Definition names s k i:=Ram (top s) (output s) (StockPlan.put (tags s) k i) (saved s).
Definition ports s k j:=Ram (top s) (output s) (tags s) (StockPlan.put (saved s) k j).
Definition finish s k i use := if use:bool then match saved s k with
  | Some j=>push (ConversionWire.cite j i i) s
  | None=>ports (push (ConversionWire.port i i) s) k (top s) end
  else push (ConversionWire.port i i) s.
Definition advance s r := match r with
| StockPlan.field n=>push (ConversionWire.marker n) s
| StockPlan.reset=>Ram (top s) (output s) clean clean
| StockPlan.compare use k _=>match tags s k with
  | Some i=>finish s k i use
  | None=>finish (names (push ConversionWire.fresh s) k (top s)) k (top s) use end end.
Definition agrees b (B:StockPlan.banks b) s :=
  top s=StockPlan.count b /\ output s=rev (StockPlan.stream b) /\
  (forall k,tags s k=option_map abs (StockPlan.names B k)) /\
  (forall k,saved s k=option_map (fun p=>abs (snd p)) (StockPlan.transports B k)).
Lemma up {g} (i:Fin g) : abs (fsucc i)=abs i.
Proof. unfold CompactRefinement.absolute;cbn;lia. Qed.
Lemma zero g : abs (@fzero g)=g.
Proof. unfold CompactRefinement.absolute;cbn;lia. Qed.
Lemma lifted b (B:StockPlan.banks b) s e c T v
  (E:StockRelease.written (TheoremFile.entry (StockPlan.lib b) c T) (fin_match v (StockPlan.mark b)) (StockPlan.stream b++[e])) :
  agrees b B s->agrees _ (StockPlan.extend b B c T v _ E) (push e s).
Proof.
  intros [N [W [K V]]];split;[cbn;congruence|];split;[cbn;rewrite rev_app_distr;cbn;congruence|].
  split;intro a.
  - change (tags s a=option_map abs (option_map fsucc (StockPlan.names B a))).
    rewrite K;destruct (StockPlan.names B a);cbn [option_map];now rewrite ?up.
  - change (saved s a=option_map (fun p=>abs (snd p)) (option_map StockPlan.promote (StockPlan.transports B a))).
    rewrite V;destruct (StockPlan.transports B a) as [[p j]|];cbn [option_map StockPlan.promote snd];now rewrite ?up.
Qed.
Lemma fresh b (B:StockPlan.banks b) s k N : agrees b B s->
  agrees _ (StockPlan.add_name b B k N) (names (push ConversionWire.fresh s) k (top s)).
Proof.
  intro A;pose proof (lifted _ _ _ ConversionWire.fresh _ _ _ (StockPlan.emitted (StockPlan.tagged b k)) A) as [L [D [K P]]].
  split;[exact L|];split;[exact D|];split;[|exact P]. intro a.
  cbn [names tags StockPlan.add_name StockPlan.names]; unfold StockPlan.put.
  destruct (Nat.eqb a k);[cbn [option_map]|apply K]. f_equal;change (top s=abs (@fzero (StockPlan.count b)));rewrite zero;exact (proj1 A).
Qed.
Lemma inline b (B:StockPlan.banks b) s k i H N keep : agrees b B s ->
  let r:=push (ConversionWire.port (abs i) (abs i)) s in
  agrees _ (StockPlan.add_port b B i k H N keep) (if keep then ports r k (top s) else r).
Proof.
  intro A;pose proof (lifted _ _ _ _ _ _ _ (StockPlan.emitted (StockPlan.ident b i k H)) A) as [L [D [K P]]].
  destruct keep;split;try exact L;split;try exact D;split;try exact K;try exact P. intro a.
  cbn [ports saved StockPlan.add_port StockPlan.transports];unfold StockPlan.put.
  destruct (Nat.eqb a k);[cbn [option_map snd]|apply P]. f_equal;change (top s=abs (@fzero (StockPlan.count b)));rewrite zero;exact (proj1 A).
Qed.
Lemma closed b (B:StockPlan.banks b) s k i N keep : agrees b B s ->
  let '(existT _ d C):=StockPlan.close_gate b B k i N keep in agrees d C (finish s k (abs i) keep).
Proof.
  intro A;unfold StockPlan.close_gate,finish. destruct A as [L [D [K V]]] eqn:E.
  destruct keep;[rewrite V|exact (inline b B s k i (StockPlan.named B k i N) N false A)]. generalize (StockPlan.reusable B k).
  generalize (StockPlan.transports B k);intros [[j p]|] cache;cbn [StockPlan.choose_port option_map snd].
  - assert (J:j=i) by (destruct (cache j p eq_refl) as [H _];congruence). subst j.
    apply lifted;auto.
  - exact (inline _ _ _ _ _ _ _ true A).
Qed.
Theorem one b (B:StockPlan.banks b) s r H : agrees b B s ->
  let '(existT _ d C):=StockPlan.advance b B r H in agrees d C (advance s r).
Proof.
  intro A;destruct r as [n|keep a b'|];cbn [advance StockPlan.advance].
  - apply lifted,A.
  - rewrite (proj1 (proj2 (proj2 A)) a).
    assert (K:forall slot (N:StockPlan.names B a=slot),
      let '(existT _ d C):=StockPlan.choose_name b B a keep slot N in agrees d C
        (match option_map abs slot with Some i=>finish s a i keep |None=>finish (names (push ConversionWire.fresh s) a (top s)) a (top s) keep end)).
    { intros [i|] N;cbn [StockPlan.choose_name option_map];[apply closed,A|].
      match goal with |- context[StockPlan.close_gate ?d ?C ?a ?j ?E ?k] =>
        pose proof (closed d C _ a j E k (fresh b B s a N A)) as Z end.
      assert (F:abs (@fzero (StockPlan.count b))=top s) by (rewrite zero;symmetry;exact (proj1 A)).
      change (abs (@fzero (StockPlan.count b))) with (@CompactRefinement.absolute (StockPlan.count (StockPlan.tagged b a)) fzero) in F.
      rewrite F in Z;exact Z. }
    exact (K _ eq_refl).
  - destruct A as [N [W _]];repeat split;auto.
Qed.
Fixpoint run s rs:=match rs with []=>s | r::xs=>run (advance s r) xs end.
Theorem identical b (B:StockPlan.banks b) s rs H : agrees b B s ->
  output (run s rs)=rev (StockPlan.stream (StockPlan.assemble b B rs H)).
Proof. revert b B s H;induction rs;intros b B s H A;cbn [run StockPlan.assemble];[apply A|].
  pose proof (one b B s a (Forall_inv H) A) as K;destruct (StockPlan.advance b B a (Forall_inv H));now apply IHrs.
Qed.
Theorem emitted rs H : rev (output (run start rs))=StockPlan.stream (StockPlan.compile rs H).
Proof. rewrite (identical _ (StockPlan.blank StockPlan.initial) _ _ H);[apply rev_involutive|repeat split;reflexivity]. Qed.
Print Assumptions emitted.

(** In the RAM model both banks start empty and occupy keyed word slots.
    A reset switches to a fresh row namespace. Charge one dispatch, each
    slot read or write, and each emitted entry (at most 73 wire bytes). *)
Definition issue s r := match r with
| StockPlan.field n=>(push (ConversionWire.marker n) s,2)
| StockPlan.reset=>(Ram (top s) (output s) clean clean,2)
| StockPlan.compare share k _=>
  let '(s',i,w):=match tags s k with Some i=>(s,i,2) |None=>(names (push ConversionWire.fresh s) k (top s),top s,4) end in
  if share then match saved s' k with
  | Some j=>(push (ConversionWire.cite j i i) s',w+2)
  | None=>(ports (push (ConversionWire.port i i) s') k (top s'),w+3) end
  else (push (ConversionWire.port i i) s',w+1) end.
Lemma issued s r : fst (issue s r)=advance s r /\ snd (issue s r)<=7.
Proof. destruct r as [n|sh a b|];[split;cbn;auto with arith| |split;cbn;auto with arith]. cbn [issue advance].
  unfold finish;destruct (tags s a),sh;cbn [names push saved];try destruct (saved s a);cbn;auto with arith.
Qed.
Fixpoint measured s rs := match rs with []=>(s,0) | r::xs=>
  let '(t,x):=issue s r in let '(u,y):=measured t xs in (u,x+y) end.
Theorem work s rs : fst (measured s rs)=run s rs /\ snd (measured s rs)<=7*length rs.
Proof. revert s;induction rs;intro s;[split;reflexivity|]. cbn [measured run].
  pose proof (issued s a) as H;destruct (issue s a) as [t x];destruct (IHrs t) as [E C];destruct (measured t rs) as [u v];cbn in H,E,C.
  destruct H as [-> L];cbn;split;auto;lia.
Qed.
Print Assumptions work.
