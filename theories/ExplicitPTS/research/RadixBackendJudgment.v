From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec CompactRecords RAMInput RAMCode TreeEncoding TreeSpine FileBindings RecordRequests RecordContents
 NetWords NetBits NetAdd NetFrontRates NetBitVerdict NetUniform Serial PRAMPortData RAMPortGraph RAMPortTrace RAMPortInjection.
From PTSrk.ExplicitPTS.research Require RadixBackendStream RadixFront RadixSerial.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module H:=RadixBackendStream. Module I:=H.I. Module X:=H.X. Module B:=H.B. Module T:=H.T. Module S:=H.S.

(** The port path ends with an indexed packet (or zero). This function
    interprets that packet; its evaluation is not a port step or a cost
    charge. It receives only the terminal graph, the encoding constant and
    the public choice of certificate format stored by the controller. *)
Definition bits_of {A:Set}(t:term H.host A):=RadixFront.read_word H.project t.
Fixpoint read_marks {A:Set}(t:term H.host A):option nat:=match t with
 |node(H.Core(I.Old(X.Old(B.New B.Base))))[]=>Some 0
 |node(H.Core(I.Old(X.Old(B.New B.Tick))))[k]=>option_map Datatypes.S(read_marks k)
 |_=>None end.
Fixpoint read_rows {A:Set}(t:term H.host A):option(list Framing.record):=match t with
 |node(H.Core(I.New I.Nil))[]=>Some[]
 |node(H.Core(I.New(I.Row s)))[arg;e;rest]=>match bits_of arg,bits_of e,read_rows rest with
   |Some a,Some end_,Some xs=>Some(Framing.Cell(Some(S.scope_tag(s,a)))(number end_)::xs)|_,_,_=>None end
 |_=>None end.
Definition calculate tree c xs n:=if tree:bool then TreeSpine.physical xs(FileBindings.file_indices xs 0)(RecordContents.contents_at xs)
 (RecordRequests.child xs 0 1)n(RecordRequests.child xs 0 2)
 else RadixSerial.check_fixed_bank false c (RecordCodec.encode xs).
Definition judge c(g:graph@{Set Set Set Set} H.host unit):option bool:=match g with
 |equation(node(H.Core(I.New(I.Indexed mode)))[r;k])(var _)=>match read_rows r,read_marks k with Some xs,Some n=>Some(calculate mode c xs n)|_,_=>None end
 |equation(node s[])(var _)=>match H.project s with Some E=>Some false|_=>None end
 |_=>None end.
Lemma word_contents {A:Set} bs:bits_of(rename H.Core(@I.word A bs))=Some bs.
Proof. unfold bits_of,I.word;induction bs;cbn [stream datum rename map RadixFront.read_word H.project H.head_at H.data I.hd X.hd B.hd T.hd S.hd S.F.hd S.read_head S.F.read_head];now rewrite ?IHbs. Qed.
Lemma row_contents {A:Set} rs:read_rows(rename H.Core(@I.rows A rs))=Some(map I.decoded rs).
Proof. induction rs as[|[[s v]e]rs IH];[reflexivity|];cbn[I.rows rename map read_rows];now rewrite !word_contents,IH. Qed.
Lemma mark_contents {A:Set} n:read_marks(rename H.Core(@I.marks A n))=Some n.
Proof. induction n;[reflexivity|];cbn[I.marks rename map read_marks];now rewrite IHn. Qed.
Definition judgment q:=match q with RAMScope.sequent G e T0=>Judgment.judgment G e T0 end.
Lemma scoped_claim ws q:RAMScope.decode(records ws)=Some q->RadixSerial.accepts_words true ws <-> aligned ws=true /\judgment q.
Proof.
 intro D;split.
 - intros [A[n[G[e[T0[R J]]]]]];apply RAMScope.decode_exact in R;assert(K:RAMScope.sequent G e T0=q)by congruence;split;[exact A|now rewrite <-K].
 - destruct q as[n G e T0];intros[A J];split;[exact A|];exists n,G,e,T0;split;[now apply RAMScope.decode_exact|exact J].
Qed.
Lemma demands_scope mode ws:RadixSerial.accepts_words mode(map number ws)->S.accepted mode ws=true.
Proof. destruct mode;intros[A[n[GG Y]]].
 - destruct Y as[e[T0[R J]]];apply S.tree_scope_exact;split;[exact A|eauto].
 - destruct Y as[R J];apply S.file_scope_exact;split;[exact A|eexists;split;[exact R|apply CompactScope.encoded_scope]].
Qed.
Lemma calculated mode c ws x n:S.accepted mode ws=true->B.extracted mode(records(map number ws))x n->
 calculate mode c(RAMLayout.emit 0 x[])n=RadixSerial.check_bank mode(map number ws).
Proof.
 intros Good Data;apply Bool.eq_true_iff_eq;rewrite RadixSerial.check_bank_exact;destruct mode.
 - destruct Data as[cl[D[-> ->]]];rewrite(scoped_claim _ D);apply S.tree_scope_exact in Good as[A _];rewrite A;cbn[calculate].
   destruct cl as[g G e T0];set(q:=local_claim(RAMScope.sequent G e T0));fold q;set(xs:=RAMLayout.emit 0(TreeEncoding.scratch q)[]);
   change (TreeEncoding.spine_at 0 xs q (RecordContents.contents_at xs)=true <->true=true /\Judgment.judgment G e T0).
   destruct(RecordContents.contents_laws xs)as[R[E P]];pose proof(@TreeEncoding.scratch_decision_at 0 g G e T0 (RecordContents.contents_at xs) R E P)as Law;fold q xs in Law;tauto.
 - destruct Data as[f[Pr[-> _]]];unfold S.accepted,S.F.accepted_frame in Good;repeat rewrite andb_true_iff in Good;destruct Good as[[A Fr] _].
   destruct(RecordContents.framed_file_total _ Fr)as[z[Z Rep]];rewrite Pr in Z;injection Z as X0;subst z;apply RAMFileLayout.file_offsets in Rep.
   cbn[calculate];rewrite <-Rep,RadixSerial.check_fixed_bank_agrees,RadixSerial.check_bank_exact;unfold RadixSerial.accepts_words.
   destruct(RecordCodec.record_roundtrip(records(map number ws)))as[Aligned Back];now rewrite Aligned,Back,A.
Qed.
Lemma packet_exact mode c ws x rs n:S.accepted mode ws=true->B.extracted mode(records(map number ws))x n->
 map I.decoded rs=RAMLayout.emit 0 x[] ->calculate mode c(map I.decoded rs)n=RadixSerial.check_bank mode(map number ws).
Proof. intros Good Data Em;eapply eq_trans;[exact(f_equal (fun ys=>calculate mode c ys n) Em)|now apply calculated]. Qed.
Theorem result_exact mode c ws g:H.result mode ws g->judge c g=Some(RadixSerial.check_bank mode(map number ws)).
Proof.
 intros[u[-> Out]];unfold I.outcome in Out;destruct(S.accepted mode ws)eqn:Good.
 - destruct Out as[x[rs[n[Read[Em ->]]]]];cbn[I.completed place rename map judge];rewrite row_contents,mark_contents;f_equal;now apply (@packet_exact mode c ws x rs n).
 - subst u;cbn[place rename map judge];destruct(RadixSerial.check_bank mode(map number ws))eqn:C;[|reflexivity];apply RadixSerial.check_bank_exact,demands_scope in C;congruence.
Qed.
Theorem serial_packet_decision c mode bs:2<=c->exists g d,RAMPortTrace.path H.positive(H.rules c)(H.input c mode bs)d d g /\
 judge c g=Some(RadixSerial.decide mode c bs)/\d<=(3300+750*c)*(length bs+2).
Proof.
 intro C;destruct(bracket c(length bs)ltac:(lia))as[q[L U]];destruct(Nat.eq_dec(length bs)(Serial.bits c q))as[Eq|Ne].
 - set(ws:=chunks q(width c q)bs);destruct(@chunk_spec q(width c q)bs Eq)as[Back[Count Width]];fold ws in Back,Count,Width.
   assert(W:Forall(fun w:list bool=>length w=width c(length ws))ws)by now rewrite Count.
   destruct(@H.serial_index c mode ws ltac:(lia) W)as[g[d[P[R K]]]];exists g,d;rewrite <-Back;split;[exact P|split;[rewrite RadixSerial.complete_word_stream by auto||lia;apply result_exact,R|lia]].
 - assert(Bad:forall j,length bs<>Serial.bits c j).
   { intro j;destruct(Nat.le_gt_cases j q);[pose proof(NetBitVerdict.monotone_bits c j q H)|pose proof(NetBitVerdict.monotone_bits c(S q)j H)];lia. }
   destruct(@H.impossible_length c mode bs ltac:(lia) Bad)as[d[P[_ Cost]]];exists(RadixFront.result H.data []),d;split;[exact P|split;[|nia]].
   destruct(serial_bit_reject c bs ltac:(lia) Bad)as[r[Go Bnd]];unfold RadixSerial.decide;rewrite(@RadixSerial.front_done c bs r Rejected Go)by(try reflexivity;nia);reflexivity.
Qed.
Theorem serial_packet_exact c mode bs:2<=c->exists g d,RAMPortTrace.path H.positive(H.rules c)(H.input c mode bs)d d g /\
 (judge c g=Some true <->exists ws,concat ws=bs /\Forall(fun x:list bool=>length x=width c(length ws))ws /\RadixSerial.accepts_words mode(map number ws)) /\
 d<=(3300+750*c)*(length bs+2).
Proof. intro C;destruct(@serial_packet_decision c mode bs C)as[g[d[P[R K]]]];exists g,d;split;[exact P|split;[rewrite R,<-RadixSerial.serial_decision by assumption;destruct(RadixSerial.decide mode c bs);intuition congruence|exact K]]. Qed.
Print Assumptions packet_exact.
Print Assumptions result_exact.
Print Assumptions serial_packet_decision.
Print Assumptions serial_packet_exact.
