From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetAdd NetALU NetControl NetPropagate NetCompare NetBatch NetGates NetCircuit NetCost NetAccess NetEnv NetMemory NetVector NetProgram NetStage NetBounds NetStore NetInput NetScheduleBound.
From PTSrk.ExplicitPTS Require Import Routing SortingNetwork.
Import ListNotations.
Definition active x:=match x with Blank=>false|_=>true end.
Fixpoint ones {h} (t:bank tree h):=match t with lane x=>flag_bits(active x)|fork l r=>plus (ones l)(ones r)false end.
Lemma count_value h (t:bank tree h) :number(ones t)=length(filter active(flatten t)) /\length(ones t)<=h+1.
Proof. induction t as [x|h l [L Wl] r [R Wr]];cbn [ones flatten].
  - rewrite flag_value;cbn [filter];destruct(active x);cbn;lia.
  - rewrite plus_value,filter_app,length_app,L,R;pose proof(plus_length(ones l)(ones r)false);cbn [Nat.b2n];lia.
Qed.
Definition entry_width w t:=t=Blank \/exists bs,t=stream bs /\length bs<=w.
Lemma count_trace h w (t:bank tree h) : (forall i,i<2^h->entry_width w(read t i))->exists d v,
  trace(Job CountBank (encode(fun a=>a)t)[])d v [stream(ones t)] /\
  d<=(h+1)*(6*h+3*w+20) /\ v<=((h+1)*(6*h+3*w+20))*2^h.
Proof.
  induction t as [x|h l L r R];intros P.
  - destruct(P 0 ltac:(cbn;lia)) as [E|[bs [E W]]];cbn [read] in E;subst x.
    + exists 2,2;split;[do 2(eapply job;[reflexivity|]);constructor|cbn [Nat.pow];lia].
    + destruct bs as [|b bs];[exists 2,2;split;[do 2(eapply job;[reflexivity|]);constructor|cbn [Nat.pow];lia]|].
      destruct(stream_size bs) as [C A];destruct(keep_after_erase _ (Bit true Nil) C) as [d [v [T [D V]]]].
      eexists;eexists;split;[do 2(eapply job;[reflexivity|]);exact T|cbn [Nat.pow length] in *;lia].
  - destruct(L ltac:(intros i I;specialize(P i ltac:(rewrite Nat.pow_succ_r';lia));now rewrite read_l in P by lia)) as [dl [vl [Tl [Dl Vl]]]].
    destruct(R ltac:(intros i I;specialize(P (i+2^h) ltac:(rewrite Nat.pow_succ_r';lia));now rewrite read_r in P)) as [dr [vr [Tr [Dr Vr]]]].
    destruct(join_trace Fork1 _ _ _ _ Tl _ _ _ _ _ Tr eq_refl) as [dj [J D]].
    destruct(add_trace (ones l)(ones r)false) as [da [va [A [Da Va]]]].
    destruct(count_value h l) as [_ Wl],(count_value h r) as [_ Wr].
    eexists;eexists;split;[eapply job;[reflexivity|];eapply wait_trace;[exact J|reflexivity|eapply job;[reflexivity|exact A]]|].
    rewrite Nat.pow_succ_r';assert(0<2^h) by (pose proof(Nat.pow_nonzero 2 h ltac:(lia));lia);split;nia.
Qed.
Lemma filtered_padding n :filter active(repeat Blank n)=[]. Proof. induction n;cbn;auto. Qed.
Lemma filtered_words ws :filter active (map stream ws)=map stream ws.
Proof. induction ws as [|[|b bs] ws IH];cbn;congruence. Qed.
Theorem physical_length h w ws t : regular h t->words t=map stream ws++repeat Blank (2^h-length ws)->
  Forall(fun xs:list bool=>length xs<=w)ws->exists bs d v,
  NetCircuit.runs(Begin (Op CountInput)t)d v (stream bs) /\number bs=length ws /\length bs<=h+1 /\
  d<=(h+1)*(6*h+3*w+20)+2 /\ v<=((h+1)*(6*h+3*w+20))*2^h+2.
Proof.
  intros R E B;destruct(raw_bank _ _ R) as [a <-];rewrite regular_words,map_id in E.
  assert (W:forall i,i<2^h -> entry_width w(read a i)).
  { intros i I;assert(F:In (read a i)(flatten a)) by (rewrite <-(flat_index a i Blank I);apply nth_In;now rewrite flat_size).
    rewrite E in F;apply in_app_or in F as [W|P].
    - apply in_map_iff in W as [bs [<- J]];right;exists bs;split;[reflexivity|apply (proj1 (Forall_forall _ _) B);exact J].
    - left;apply repeat_spec in P;assumption. }
  destruct(count_trace _ _ _ W) as [d [v [T [D V]]]];destruct(count_value _ a) as [N L];rewrite E,filter_app,filtered_padding,filtered_words,app_nil_r,length_map in N.
  exists(ones a);eexists;eexists;split;[eapply op_external;[reflexivity|exact T|reflexivity]|intuition lia].
Qed.
