From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetAdd NetALU NetControl NetPropagate NetBatch NetGates NetCircuit NetCost NetVector NetInput NetCount NetTemplate NetNumerals NetFrameTemplate NetFrameWidth NetFraming NetEmit.
From PTSrk.ExplicitPTS Require Routing SortingNetwork Framing PRAMProgram FrameDriver.
Import ListNotations.

(** The only initial object is the input. Counting, division by four,
    zero testing, predecessor and construction of the scan clock consume
    or copy their operands using the same physical primitives as the ALU. *)
Inductive site := BothInputs | CountResult (raw:tree) | Normalized (raw:tree)(aligned:bool)
  | FirstCopy(raw:tree)(aligned:bool) | SecondCopy(raw field:tree)(aligned:bool)
  | Previous(raw field clock:tree)(aligned:bool) | Deliver.
Inductive state := WordFront(p:NetWords.net)|BitFront(p:NetBits.conf)|Balanced(raw:tree)
  | Running(s:site)(m:NetCircuit.machine) | At(s:site)(x:tree)
  | LowOne(raw rest:tree)(low:bool) | ClockRoot(raw n last clock:tree)(aligned:bool)
  | Emitting(raw:tree)(p:NetEmit.device) | Halt(x:tree).
Definition normalize raw yes t:=Running (Normalized raw yes)(External One (cell_operation Normalize t)).
Definition fields_ready k raw n last clock ok:=Emitting raw (Prefix(prefix_sites k)clock ok(Cell n(Cell last(Cell(Bit true Nil) Nil)))[]).
Definition move k c x :state*nat := match x with
  | WordFront(Answer t)=>(Balanced t,1)
  | WordFront p=>match NetWords.fire p with Some q=>(WordFront q,1)|_=>(x,0)end
  | BitFront Rejected=>(Halt Nil,1) | BitFront(Pack(Answer t))=>(Balanced t,1)
  | BitFront p=>match NetBits.fire c p with Some q=>(BitFront q,1)|_=>(x,0)end
  | Balanced t=>(Running BothInputs (Begin(Op Copy)t),1)
  | Running s (Return t)=>(At s t,1)
  | Running s m=>let '(u,v):=round m in(Running s u,v)
  | At BothInputs (Cell raw second)=>(Running(CountResult raw)(Begin(Op CountInput)second),1)
  | At(CountResult raw)Nil=>(LowOne raw Nil false,1)
  | At(CountResult raw)(Bit b tl)=>(LowOne raw tl b,1)
  | LowOne raw Nil b=>(normalize raw (negb b) Nil,1)
  | LowOne raw (Bit q t)b=>(normalize raw (negb(b||q))t,1)
  | At(Normalized raw a)n=>(Running (FirstCopy raw a)(Begin(Op Copy)n),1)
  | At(FirstCopy raw a)(Cell n second)=>(Running(SecondCopy raw n a)(Begin(Op Copy)second),1)
  | At(SecondCopy raw n a)(Cell clock t)=>(Running(Previous raw n clock a)
       (External One(Job(Compute PRAMProgram.Minus)(Cell t(Bit true Nil))[])),1)
  | At(Previous raw n clock a)t=>(ClockRoot raw n t clock a,1)
  | ClockRoot raw n last Nil a=>(fields_ready k raw n last(Bit false Nil)false,1)
  | ClockRoot raw n last (Bit b tl)a=>(fields_ready k raw n last(Bit b tl)a,1)
  | Emitting raw(Output p)=>(Running Deliver(Begin p raw),1)
  | Emitting raw p=>let '(u,v):=NetEmit.advance p in(Emitting raw u,v)
  | At Deliver t=>(Halt t,1)
  | _=>(x,0) end.
Inductive path k c :state->nat->nat->state->Prop:=
| stationary x:path k c x 0 0 x
| contract x y d v u w:move k c x=(y,w)->path k c y d v u->path k c x(S d)(w+v)u.
Lemma append_path k c a d v b:path k c a d v b->forall e u t,path k c b e u t->path k c a(d+e)(v+u)t.
Proof. induction 1;intros;cbn;auto;rewrite <-Nat.add_assoc;eapply contract;eauto. Qed.
Lemma run_inside k c s m d v x:NetCircuit.runs m d v x->path k c(Running s m)(S d)(S v)(At s x).
Proof. induction 1 as [x|m t d u w x Live Tick T IH].
  - eapply contract with(w:=1);[reflexivity|constructor].
  - replace(S(w+u)) with(w+S u) by lia;eapply contract;[|exact IH];destruct m;try(exfalso;eapply Live;reflexivity);
    cbn [move];rewrite Tick;reflexivity. Qed.
Lemma copy_program x:copyable x->exists d v,NetCircuit.runs(Begin(Op Copy)x)d v(Cell x x) /\d<=3*height x+2 /\v<=3*agents x+2.
Proof. intros C;destruct(joined_copy x C)as [d [v [T [D V]]]];eexists;eexists;split;[eapply op_external;[reflexivity|exact T|reflexivity]|lia]. Qed.
Lemma raw_cost h i ws t:regular h t->words t=map stream ws++repeat Blank (2^h-length ws)->
  Forall(fun xs:list bool=>length xs<=i)ws ->copyable t /\height t<=h+i+2 /\ agents t+1<=(i+3)*2^h.
Proof. intros R E B;destruct(raw_bank _ _ R)as [a <-];rewrite regular_words,map_id in E.
  assert(P:forall j,j<2^h->physical (S i)(SortingNetwork.read a j)).
  { intros j J;assert(I:In (SortingNetwork.read a j)(SortingNetwork.flatten a)) by
      (rewrite <- (flat_index a j Blank J);apply nth_In;now rewrite flat_size).
    rewrite E in I;apply in_app_or in I as [I|I];[apply in_map_iff in I as [bs [<- Inb]]|apply repeat_spec in I;rewrite I;split;[constructor|cbn;lia]].
    destruct(stream_size bs)as [C A];split;[exact C|rewrite A;apply le_n_S;exact(proj1(Forall_forall _ _) B bs Inb)]. }
  destruct(bank_size_on h(fun x=>x)a(S i) P) as [C [D V]];split;[exact C|split;[lia|replace(i+3)with(S i+2)by lia;exact V]]. Qed.
Lemma split_count k c raw xs:path k c(At(CountResult raw)(stream xs))2 2(normalize raw(aligned_bits xs)(stream(tl(tl xs)))).
Proof. destruct xs as [|[|][|b xs]];do 2(eapply contract with(w:=1);[reflexivity|]);constructor. Qed.
Lemma erase_clock k c raw n last a:path k c(ClockRoot raw (stream(numeral n)) last(stream(numeral n))a)1 1
 (fields_ready k raw (stream(numeral n))last(stream(clockword n))(a && negb(n=?0))).
Proof. destruct n as [|n];[destruct a;eapply contract with(w:=1);[reflexivity|constructor|reflexivity|constructor]|].
  assert(Nonempty:numeral(S n)<>[]) by (intro E;pose proof(numeral_value(S n));rewrite E in H;discriminate).
  unfold clockword;destruct(numeral(S n));[contradiction|rewrite Bool.andb_true_r;eapply contract with(w:=1);[reflexivity|constructor]]. Qed.
Lemma scale_work a k:0<k->a<=a*k. Proof. intro H;rewrite <-(Nat.mul_1_r a) at 1;apply Nat.mul_le_mono_l;lia. Qed.
Definition setup_rounds h i:=(h+1)*(6*h+3*i+20)+arithmetic_bound(h+1)+30*(h+i+4).
Theorem prepare k c h i ws t:regular h t->words t=map stream ws++repeat Blank(2^h-length ws)->
 Forall(fun xs:list bool=>length xs<=i)ws->exists d v,
 path k c(Balanced t)d v(Emitting t(begin_frame k(length ws))) /\d<=setup_rounds h i /\v<=setup_rounds h i*2^h.
Proof.
 intros R E W;destruct(raw_cost _ _ _ _ R E W)as [C [H A]],(copy_program _ C)as [dc [vc [Cp [Dc Vc]]]].
 destruct(physical_length _ _ _ _ R E W)as [bs [dl [vl [Count [N [Len [Dl Vl]]]]]]].
 set(n:=length ws/4);set(a:=aligned_bits bs);set(ys:=tl(tl bs)).
 assert (Q:number ys=n) by (unfold ys,n;rewrite quarter_value,N;reflexivity).
 assert (Y:length ys<=h+1) by (unfold ys;destruct bs as [|b [|b' bs]];cbn [length tl] in *;lia).
 destruct(trim_trace ys) as [dz [vz [Tr [Dz Vz]]]];rewrite canonical_numeral,Q in Tr.
 pose proof(embed _ _ _ _ Tr One _ eq_refl)as Trim.
 assert(NLen:length(numeral n)<=h+1).
 { unfold numeral;rewrite digits_length;apply Nat.log2_up_le_pow2;[lia|];pose proof(word_range ys)as V;rewrite Q in V;assert(2^length ys<=2^(h+1))by(apply Nat.pow_le_mono_r;lia);lia. }
 destruct(stream_size(numeral n))as [Cw Aw],(copy_program _ Cw)as [dw [vw [Cpw [Dw Vw]]]];pose proof(height_size _ Cw).
 destruct(instruction_trace PRAMProgram.Minus(numeral n)[true](h+1) NLen ltac:(cbn [length];lia))
   as [raw [de [ve [Last [Num [_ [De Ve]]]]]]].
 rewrite canonical_value,numeral_value in Num;change(number raw=n-1)in Num;rewrite canonical_numeral,Num in Last.
 pose proof(embed _ _ _ _ Last One _ eq_refl)as Dec.
 assert(Start: fields_ready k t (stream(numeral n)) (stream(numeral(n-1))) (stream(clockword n)) (a && negb(n=?0))=
   Emitting t(begin_frame k(length ws))) by (unfold a;rewrite aligned_value,N;reflexivity).
 rewrite <-Start. eexists;eexists;split.
 - eapply contract with(w:=1);[reflexivity|];eapply append_path;[apply run_inside;exact Cp|].
   eapply contract with(w:=1);[reflexivity|];eapply append_path;[apply run_inside;exact Count|].
   eapply append_path;[apply split_count|];eapply append_path;[apply run_inside;exact Trim|].
   eapply contract with(w:=1);[reflexivity|];eapply append_path;[apply run_inside;exact Cpw|].
   eapply contract with(w:=1);[reflexivity|];eapply append_path;[apply run_inside;exact Cpw|].
   eapply contract with(w:=1);[reflexivity|];eapply append_path;[apply run_inside;exact Dec|].
   eapply contract with(w:=1);[reflexivity|apply erase_clock].
 - clear Cp Count Tr Trim Cpw Last Dec R E W C Cw Start N Q Num.
   unfold setup_rounds;set(W:=2^h)in *;assert(0<W) by (unfold W;pose proof(Nat.pow_nonzero 2 h ltac:(lia));lia).
   split;[lia|]. set(K:=arithmetic_bound(h+1))in *.
   assert(K<=K*W)by(now apply scale_work).
   assert(20*(h+i+4)<=20*(h+i+4)*W)by(now apply scale_work).
   assert((i+3)*W<=(h+i+4)*W) by(apply Nat.mul_le_mono_r;lia).
   rewrite !Nat.mul_add_distr_r,<-!Nat.mul_assoc in *;lia.
Qed.
Lemma terminal_only p d v q:ticks p d v q->forall code,p=Output code->q=Output code /\v=0.
Proof. induction 1 as [p|p t d v q w E T IH];intros code P;subst;[auto|];cbn [advance]in E;inversion E;subst;apply(IH _ eq_refl). Qed.
Lemma output_case p:{code |p=Output code}+{forall code,p<>Output code}.
Proof. destruct p;try(right;discriminate);left;eexists;reflexivity. Qed.
Lemma emission_inside k c raw p d v q: ticks p d v q->forall code,q=Output code->
 exists e,path k c(Emitting raw p)e(S v)(Running Deliver(Begin code raw))/\e<=S d.
Proof. induction 1 as [p|p t d v q w E T IH];intros code Q.
 - subst;exists 1;split;[eapply contract with(w:=1);[reflexivity|constructor]|lia].
 - destruct(output_case p) as [[op ->]|Live].
   + cbn [advance] in E;inversion E;subst;destruct(terminal_only _ _ _ _ T op eq_refl)as [R Z];injection R as <-;subst v.
     exists 1;split;[eapply contract with(w:=1);[reflexivity|constructor]|lia].
   + destruct(IH _ Q)as [e [Run Bound]];exists(S e);split;[|lia].
     replace(S(w+v))with(w+S v)by lia;eapply contract;[|exact Run].
     destruct p;try(exfalso;eapply Live;reflexivity);cbn [move];rewrite E;reflexivity. Qed.
Definition checker_rounds h i k words:=setup_rounds h i+emit_bound k (words/4)+
 NetScheduleBound.rounds_bound 6 h (frame_bits h i)(FrameDriver.driver words k)+4.
Theorem balanced_controller k c h i ws t:regular h t->words t=map stream ws++repeat Blank(2^h-length ws)->
 Forall(fun xs:list bool=>length xs<=i)ws->exists bs d v,path k c(Balanced t)d v(Halt(stream bs)) /\
 number bs=frame_answer k ws /\d<=checker_rounds h i k(length ws) /\v<=checker_rounds h i k(length ws)*2^h.
Proof. intros R E W;destruct(prepare k c h i ws t R E W)as [dp [vp [Pre [Dp Vp]]]].
 destruct(emit_program k(length ws)h(frame_bits h i))as [dm [vm [Em [Dm Vm]]]].
 destruct(emission_inside k c t _ _ _ _ Em _ eq_refl)as [de [Gen De]].
 destruct(balanced_frame h i k ws t R E W)as [bs [dr [vr [Run [N [Dr Vr]]]]]].
 exists bs;eexists;eexists;split.
 - eapply append_path;[exact Pre|eapply append_path;[exact Gen|eapply append_path;[apply run_inside;exact Run|eapply contract with(w:=1);[reflexivity|constructor]]]].
 - split;[exact N|];unfold checker_rounds;assert(0<2^h) by (pose proof(Nat.pow_nonzero 2 h ltac:(lia));lia);split;nia. Qed.
Lemma word_path k c w p q: NetWords.runs w p q->forall t,q=Answer t->path k c(WordFront p)(S w)(S w)(Balanced t).
Proof. induction 1 as [p|p b q w E T IH];intros t Q;[subst;eapply contract with(w:=1);[reflexivity|constructor]|].
 eapply contract with(w:=1);[|apply IH;exact Q];destruct p;[cbn [move];rewrite E;reflexivity|discriminate]. Qed.
Lemma bit_path k c w p q:NetBits.run c w p q->forall s,(exists t,q=Pack(Answer t)/\s=Balanced t)\/q=Rejected /\s=Halt Nil->
 path k c(BitFront p)(S w)(S w)s.
Proof. induction 1 as [p|p b q w E T IH];intros s Q.
 - destruct Q as [[t [-> ->]]|[-> ->]];eapply contract with(w:=1);[reflexivity|constructor|reflexivity|constructor].
 - eapply contract with(w:=1);[|apply IH;exact Q];destruct p as [| |[|]];try discriminate;cbn [move];rewrite E;reflexivity. Qed.
Theorem words_controller k c i ws:Forall(fun xs:list bool=>length xs<=i)ws->
 let h:=Nat.log2_up(length ws)in let limit:=checker_rounds h i k(length ws)in exists bs d v,
 path k c(WordFront(Meet Wrap(chain(map stream ws))[Nil]))d v(Halt(stream bs))/\
 number bs=frame_answer k ws /\d<=64*(length ws+1)+1+limit /\v<=64*(length ws+1)+1+limit*2^h.
Proof. intros W h limit;destruct(serial_word_bank(map stream ws))as [b [t [T [R [E B]]]]];rewrite length_map in R,E,B;fold h in R,E.
 destruct(balanced_controller k c h i ws t R E W)as [bs [d [v [Run [N [D V]]]]]].
 exists bs;eexists;eexists;split;[eapply append_path;[eapply word_path;[exact T|reflexivity]|exact Run]|fold limit in D,V;intuition lia]. Qed.
Theorem bits_controller k c ws:0<c->Forall(fun xs:list bool=>length xs=NetBits.width c(length ws))ws->
 let h:=Nat.log2_up(length ws)in let limit:=checker_rounds h(NetBits.width c(length ws))k(length ws)in exists bs d v,
 path k c(BitFront(boundary_state c 0(concat ws)[]))d v(Halt(stream bs))/\number bs=frame_answer k ws /\
 d<=(100+c)*(length(concat ws)+1)+1+limit /\v<=(100+c)*(length(concat ws)+1)+1+limit*2^h.
Proof. intros C W h limit;destruct(serial_bit_bank c ws C W)as [b [t [T [R [E B]]]]].
 destruct(balanced_controller k c h (NetBits.width c(length ws)) ws t R E ltac:(eapply Forall_impl;[|exact W];intros a A;change(length a<=NetBits.width c(length ws));change(length a=NetBits.width c(length ws)) in A;lia))as [bs [d [v [Run [N [D V]]]]]].
 exists bs;eexists;eexists;split;[eapply append_path;[eapply bit_path;[exact T|left;exists t;auto]|exact Run]|fold limit in D,V;intuition lia]. Qed.
Theorem reject_length k c bs:0<c->(forall n,length bs<>Serial.bits c n)->exists d,path k c(BitFront(boundary_state c 0 bs []))d d(Halt Nil)
 /\d<=(30+4*c)*(length bs+2)+1.
Proof. intros C Bad;destruct(serial_bit_reject c bs C Bad)as [b [T B]];exists(S b);split;[eapply bit_path;[exact T|right;auto]|lia]. Qed.
