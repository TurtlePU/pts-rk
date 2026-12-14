From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia Arith.Wf_nat.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace
 NetNativeRules NetPortNative Framing RAMFrameLanes RAMParallelFrame PRAMProgram RecordCodec.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.

(** The partial decoder retains all six low opcode bits. One extra bit
    records whether a higher bit was set. It also distinguishes zero at
    every input width, even on malformed input. *)
Record small := Small { a0:bool; a1:bool; a2:bool; a3:bool; a4:bool; a5:bool; high:bool }.
Definition zero:=Small false false false false false false false.
Definition digit x s:=Small x (a0 s) (a1 s) (a2 s) (a3 s) (a4 s) (a5 s || high s).
Definition low s:=number [a0 s;a1 s;a2 s;a3 s;a4 s;a5 s].
Definition decode s:=if high s then 64 else low s.
Fixpoint short bs:=match bs with []=>zero|x::xs=>digit x (short xs) end.
Lemma decoded bs : decode (short bs)=Nat.min 64 (number bs).
Proof.
  induction bs as [|x xs IH];[reflexivity|]. cbn [short number];remember (short xs) as s;clear Heqs.
  destruct s as [a b c d e f h];cbn [decode high short number digit a5] in *.
  change ((if f || h then 64 else low (Small x a b c d e (f || h)))=Nat.min 64 (Nat.b2n x+2*number xs)).
  destruct h,f;cbn [orb] in *;unfold decode in IH;cbn [high] in IH;unfold low in *;cbn [a0 a1 a2 a3 a4 a5 number Nat.b2n] in *;
    pose proof (Nat.b2n_le_1 a);pose proof (Nat.b2n_le_1 b);pose proof (Nat.b2n_le_1 c);
    pose proof (Nat.b2n_le_1 d);pose proof (Nat.b2n_le_1 e);pose proof (Nat.b2n_le_1 x);lia.
Qed.
Definition tag_ok t:=match t with rSort _|rVar _|rGlobal _|eSort _|eVar _|eGlobal _|eUse _|step _=>true|_=>false end.
Definition attributes id:=match which catalog id with Some t=>(true,tag_ok t) |None=>(false,false) end.
Lemma which_large n : 64<=n -> which catalog n=None.
Proof.
 intro H;unfold which,catalog;cbn [find opcode].
 repeat match goal with |- context[?k =? n] => rewrite (proj2 (Nat.eqb_neq k n)) by lia end;reflexivity.
Qed.
Lemma attributes_clip n : attributes (Nat.min 64 n)=attributes n.
Proof. unfold attributes;destruct (Nat.le_gt_cases n 64);[now rewrite Nat.min_r by lia|rewrite Nat.min_l by lia;rewrite (which_large (n:=n)) by lia;reflexivity]. Qed.
Definition exists_tag (t:option tag):=if t then true else false.
Lemma fields_valid op arg reserve :
 exists_tag(unpack op arg reserve)=
  let '(known,flexible):=attributes op in known && (flexible || (arg=?0)) && (reserve=?0).
Proof.
 unfold attributes,unpack;destruct (reserve=?0);destruct (which catalog op) as [t|];try reflexivity.
 - destruct t;cbn [exists_tag load_arg tag_ok];destruct (arg=?0);reflexivity.
 - now rewrite andb_false_r.
Qed.

Inductive phase := Op | Arg (allowed:bool) | End | Reserved.
Record cursor:=Cursor { stage:phase; ok:bool }.
Definition advance m v :=
 let k:=decode v in match stage m with
 | Op=>let '(known,allow):=attributes k in Cursor (Arg allow) (ok m && known)
 | Arg allow=>Cursor End (ok m && (allow || (k=?0)))
 | End=>Cursor Reserved (ok m)
 | Reserved=>Cursor Op (ok m && (k=?0)) end.
Definition finish m:=match stage m with Op=>ok m|_=>false end.
Definition running:=Cursor Op true.
Definition rows_ok ws:=finish (fold_left advance (map short ws) running).

Lemma clipped_zero v : (Nat.min 64 v=?0)=(v=?0).
Proof. destruct v;reflexivity. Qed.
Lemma four (flag:bool) op arg e r :
 fold_left advance (map short [op;arg;e;r]) (Cursor Op flag)=
 Cursor Op (flag && exists_tag (unpack (number op) (number arg) (number r))).
Proof.
 cbn [map fold_left];unfold advance;cbn [stage ok];rewrite !decoded,attributes_clip.
 rewrite fields_valid;destruct (attributes (number op)) as [known allowed].
 cbn [stage ok];rewrite !clipped_zero;destruct flag,known,allowed;cbn;destruct (number arg=?0);reflexivity.
Qed.

(** The scan descends from the reader's actual fork-and-leaf bank and
    rebuilds it on return, including blank padding. The two reply symbols
    carry finite summaries; each original word remains available on the
    reply's auxiliary port. *)
Inductive symbol : Set :=
| Data (h:NetWords.head) | Ready | Begin | EndScan | Passed (v:bool)
| Visit (m:cursor) | Inspect | Prepend (x:bool) | Short (s:small) | Form (m:cursor)
| Back (m:cursor) | Right | Join | Check | Gate | Drop | NextDrop | Gone | EmitZero | Proceed.
Definition pos k:=match k with Data _|Ready|Passed _|Short _|Back _|Gone|Proceed=>true|_=>false end.
Definition aux k:=match k with Data h=>NetWords.arity h
 | Gone=>0 | Right|Join|NextDrop=>2 | _=>1 end.
Definition ret {A:Set} m (t o:RAMPortGraph.term symbol A):=equation (node (Back m) [t]) o.
Definition val {A:Set} s (t o:RAMPortGraph.term symbol A):=equation (node (Short s) [t]) o.
Definition tab (p n:symbol):option(graph symbol nat):=
 let v:=@var symbol nat in match p,n with
 | Ready,Begin=>Some(equation(v 0)(node (Visit running) [node EndScan [v 1]]))
 | Data NetWords.F,Visit m=>Some(equation(v 0)(node(Visit m)[node Right[v 1;v 2]]))
 | Data NetWords.L,Visit m=>Some(equation(v 0)(node Inspect[node(Form m)[v 1]]))
 | Data NetWords.B,Inspect=>Some(equation(node(Data NetWords.B)[])(v 0))
 | Data NetWords.B,Form m=>Some(ret m (node(Data NetWords.L)[node(Data NetWords.B)[]]) (v 0))
 | Data NetWords.E,Inspect=>Some(val zero (node(Data NetWords.E)[]) (v 0))
 | Data (NetWords.Digit x),Inspect=>Some(equation(v 0)(node Inspect[node(Prepend x)[v 1]]))
 | Short s,Prepend x=>Some(val (digit x s) (node(Data(NetWords.Digit x))[v 0]) (v 1))
 | Short s,Form m=>Some(ret (advance m s) (node(Data NetWords.L)[v 0]) (v 1))
 | Back m,Right=>Some(equation(v 1)(node(Visit m)[node Join[v 0;v 2]]))
 | Back m,Join=>Some(ret m (node(Data NetWords.F)[v 1;v 0]) (v 2))
 | Back m,EndScan=>Some(equation(node(Passed(finish m))[v 0])(v 1))
 | Ready,Check=>Some(equation(v 0)(node (Visit running) [node EndScan [node Gate[v 1]]]))
 | Passed true,Gate=>Some(equation(node Proceed[v 0])(v 1))
 | Passed false,Gate=>Some(equation(v 0)(node Drop[node EmitZero[v 1]]))
 | Data NetWords.F,Drop=>Some(equation(v 0)(node Drop[node NextDrop[v 1;v 2]]))
 | Data NetWords.L,Drop|Data (NetWords.Digit _),Drop=>Some(equation(v 0)(node Drop[v 1]))
 | Data NetWords.B,Drop|Data NetWords.E,Drop=>Some(equation(node Gone[])(v 0))
 | Gone,NextDrop=>Some(equation(v 0)(node Drop[v 1]))
 | Gone,EmitZero=>Some(equation(node(Data NetWords.E)[])(v 0))
 | _,_=>None end.
Definition tested p n:=match tab p n with None=>true|Some g=>
 pos p && negb(pos n) && conserved(free_names g)(seq 0(aux p+aux n)) &&
 bound_ok g && graph_arity aux g && (size g<=?4) end.
Lemma all_rows p n : tested p n=true.
Proof.
 destruct p,n;try destruct h;try destruct v;reflexivity.
Qed.
Theorem signature : rules_well_formed pos aux tab 4.
Proof.
 intros p n rhs T;pose proof(all_rows p n)as H;unfold tested in H.
 rewrite T,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
 destruct H as [[[[[P N] F] B] A] L];repeat split;auto using conservation,internal_ok.
Qed.

From PTSrk.ExplicitPTS.research Require RadixBackendWire.
Definition lit {A:Set} := @datum symbol Data A (fun _=>node(Data NetWords.E) []).
Definition inspect_word {A:Set} bs (o:RAMPortGraph.term symbol A):=
 equation(lit(stream bs))(node Inspect[o]).
Lemma word_trace {A:Set} bs (o:RAMPortGraph.term symbol A) :
 RadixBackendWire.path pos tab (inspect_word bs o) (1+2*length bs) (1+2*length bs)
    (val (short bs) (lit(stream bs)) o).
Proof.
 revert o;induction bs as [|b bs IH];intro o.
 - apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity.
 - cbn [length];replace (1+2*S(length bs)) with (1+((1+2*length bs)+1)) by lia.
   eapply RadixBackendWire.link;[apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity|].
   eapply RadixBackendWire.link;[apply (IH (node(Prepend b)[o]))|apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity].
Qed.
Definition leaf_word (t:NetWords.tree) : option(list bool) :=
 let fix read t:= match t with NetWords.Bit b r=>b::read r|_=>[] end in
 match t with Blank=>None|_=>Some(read t) end.
Lemma word_read bs : leaf_word (stream bs)=Some bs.
Proof. unfold leaf_word;destruct bs as [|b bs];[reflexivity|];cbn [stream];f_equal;f_equal;induction bs;cbn;congruence. Qed.
Definition consume m w:=match leaf_word w with None=>m|Some bs=>advance m (short bs) end.
Definition fee w:=match leaf_word w with None=>3 |Some bs=>3+2*length bs end.
Fixpoint visits (t:NetWords.tree) := match t with
 |Leaf w=>fee w|Fork l r=>3+visits l+visits r|_=>0 end.
Definition visit {A:Set} m t (o:RAMPortGraph.term symbol A):=equation(lit t)(node(Visit m)[o]).
Definition legal_leaf w:=w=Blank \/exists bs,w=stream bs.
Theorem bank_trace {A:Set} h t:regular h t->Forall legal_leaf (NetWords.words t)->
 forall m (o:RAMPortGraph.term symbol A),RadixBackendWire.path pos tab (visit m t o) (visits t) (visits t)
   (ret (fold_left consume (NetWords.words t) m) (lit t) o).
Proof.
 induction 1 as [w|h l r L Left R RightTrace];intros Good m o.
 - inversion Good as [|? ? [->|[bs ->]]];subst;cbn [visits NetWords.words fold_left fee consume].
   + do 3 (eapply RadixBackendWire.step with (v:=1);[apply RadixBackendWire.firing;reflexivity|]);constructor.
   + unfold consume,fee;rewrite word_read. replace (3+2*length bs) with (1+((1+2*length bs)+1)) by lia.
     eapply RadixBackendWire.link;[apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity|].
     eapply RadixBackendWire.link;[apply (word_trace bs (node(Form m)[o]))|apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity].
 - cbn [NetWords.words] in Good |- *;apply Forall_app in Good as [G H];rewrite fold_left_app.
   cbn [visits];replace (3+visits l+visits r) with (1+(visits l+(1+(visits r+1)))) by lia.
   eapply RadixBackendWire.link;[apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity|].
   eapply RadixBackendWire.link;[apply (Left G m (node Right[lit r;o]))|].
   eapply RadixBackendWire.link;[apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity|].
   eapply RadixBackendWire.link;[apply (RightTrace H _ (node Join[lit l;o]))|apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity].
Qed.
Lemma no_blank_step k m : fold_left consume (repeat Blank k) m=m.
Proof. revert m;induction k;cbn;auto. Qed.
Lemma words_step ws m : fold_left consume (map stream ws) m=fold_left advance (map short ws) m.
Proof. revert m;induction ws;intro m;cbn [fold_left map];auto;rewrite IHws;unfold consume;now rewrite word_read. Qed.
Lemma work_exact h t : regular h t ->
 visits t+3=3*2^h+fold_right Nat.add 0 (map fee (NetWords.words t)).
Proof.
 induction 1;cbn [visits NetWords.words map fold_right];[cbn;lia|].
 rewrite Nat.pow_succ_r',map_app,fold_right_app.
 assert (Plus:forall xs k,fold_right Nat.add k xs=fold_right Nat.add 0 xs+k) by (induction xs;intro k;cbn;[lia|rewrite IHxs;lia]).
 rewrite Plus;lia.
Qed.
Lemma words_fee ws blank :
 fold_right Nat.add 0 (map fee (map stream ws++repeat Blank blank))=
 3*(length ws+blank)+2*length(concat ws).
Proof.
 induction ws;cbn [map List.app length concat];[induction blank;cbn;lia|].
 change (fee(stream a)+fold_right Nat.add 0 (map fee (map stream ws++repeat Blank blank))=
   3*(S(length ws)+blank)+2*length(a++concat ws)).
 unfold fee at 1;rewrite word_read,IHws,length_app;lia.
Qed.
Definition entry {A:Set} t (o:RAMPortGraph.term symbol A):=equation(node Ready [lit t])(node Begin[o]).
Definition reply {A:Set} b t (o:RAMPortGraph.term symbol A):=equation(node(Passed b)[lit t])o.
Theorem bank_gate_chain {A:Set} ws t h (o:RAMPortGraph.term symbol A) : regular h t ->
 NetWords.words t=map stream ws++repeat Blank (2^h-length ws) ->
 exists d,RadixBackendWire.path pos tab (entry t o) d d (reply (rows_ok ws) t o) /\
 d+1=6*2^h+2*length(concat ws).
Proof.
 intros R E;assert (Q:length ws<=2^h).
 { pose proof (NetWords.regular_length _ _ R) as B;rewrite E,length_app,length_map,repeat_length in B;lia. }
 assert (G:Forall legal_leaf (NetWords.words t)).
 { rewrite E;apply Forall_app;split;[apply Forall_map,Forall_forall;intros x _;right;eauto|apply Forall_forall;intros x H;apply repeat_spec in H;now left]. }
 exists (1+(visits t+1));split.
 - eapply RadixBackendWire.link;[apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity|].
   eapply RadixBackendWire.link;[apply (@bank_trace _ _ _ R G running (node EndScan[o]))|].
   rewrite E,fold_left_app,no_blank_step,words_step;apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity.
 - pose proof (work_exact R) as B;rewrite E,words_fee in B;lia.
Qed.

Definition discard {A:Set} t (o:RAMPortGraph.term symbol A):=equation(lit t)(node Drop[o]).
Definition gone {A:Set} (o:RAMPortGraph.term symbol A):=equation(node Gone[])o.
Lemma discard_word {A:Set} bs (o:RAMPortGraph.term symbol A):
 RadixBackendWire.path pos tab (discard (stream bs) o) (1+length bs) (1+length bs) (gone o).
Proof.
 induction bs;[apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity|].
 cbn [length];eapply RadixBackendWire.step with (v:=1);[apply RadixBackendWire.firing;reflexivity|apply IHbs].
Qed.
Definition drop_leaf w:=match leaf_word w with None=>2|Some bs=>2+length bs end.
Fixpoint drop_visits (t:NetWords.tree) := match t with
 |Leaf w=>drop_leaf w|Fork l r=>2+drop_visits l+drop_visits r|_=>0 end.
Lemma discard_bank {A:Set} h t:regular h t->Forall legal_leaf (NetWords.words t)->
 forall(o:RAMPortGraph.term symbol A),RadixBackendWire.path pos tab (discard t o) (drop_visits t) (drop_visits t) (gone o).
Proof.
 induction 1 as [w|h l r L Left R RightTrace];intros Good o.
 - inversion Good as [|? ? [->|[bs ->]]];subst;cbn [drop_visits].
   + do 2 (eapply RadixBackendWire.step with (v:=1);[apply RadixBackendWire.firing;reflexivity|]);constructor.
   + unfold drop_leaf;rewrite word_read;eapply RadixBackendWire.step with (v:=1);
      [apply RadixBackendWire.firing;reflexivity|apply discard_word].
 - cbn [NetWords.words] in Good;apply Forall_app in Good as [G H].
   cbn [drop_visits];replace (2+drop_visits l+drop_visits r) with (1+(drop_visits l+(1+drop_visits r))) by lia.
   eapply RadixBackendWire.link;[apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity|].
   eapply RadixBackendWire.link;[apply (Left G (node NextDrop[lit r;o]))|].
   eapply RadixBackendWire.step with (v:=1);[apply RadixBackendWire.firing;reflexivity|now apply RightTrace].
Qed.
Lemma discard_cost h t : regular h t -> 2*drop_visits t+1=visits t+2*2^h.
Proof.
 induction 1;cbn [drop_visits visits];[unfold drop_leaf,fee;destruct(leaf_word w);cbn;lia|].
 rewrite Nat.pow_succ_r';lia.
Qed.
Definition start {A:Set} t (o:RAMPortGraph.term symbol A):=equation(node Ready [lit t])(node Check[o]).
Definition outcome {A:Set} b t (o:RAMPortGraph.term symbol A):=
 if b:bool then equation(node Proceed[lit t])o else equation(node(Data NetWords.E)[])o.
Theorem bank_decision_chain {A:Set} ws t h (o:RAMPortGraph.term symbol A) : regular h t ->
 NetWords.words t=map stream ws++repeat Blank (2^h-length ws) ->
 exists d,RadixBackendWire.path pos tab (start t o) d d (outcome (rows_ok ws) t o) /\
 d<=10*2^h+3*length(concat ws).
Proof.
 intros R E.
 assert (Q:length ws<=2^h).
 { pose proof (NetWords.regular_length _ _ R) as B;rewrite E,length_app,length_map,repeat_length in B;lia. }
 assert (G:Forall legal_leaf (NetWords.words t)).
 { rewrite E;apply Forall_app;split;[apply Forall_map,Forall_forall;intros x _;right;eauto|
    apply Forall_forall;intros x H;apply repeat_spec in H;now left]. }
 pose proof(work_exact R) as V;rewrite E,words_fee in V;pose proof(discard_cost R)as D.
 set (m:=fold_left consume (NetWords.words t) running).
 assert (Flag:finish m=rows_ok ws) by (unfold m,rows_ok;now rewrite E,fold_left_app,no_blank_step,words_step).
 assert (Open:RadixBackendWire.path pos tab (start t o) (1+(visits t+1)) (1+(visits t+1))
             (equation(node(Passed(finish m))[lit t])(node Gate[o]))).
 { eapply RadixBackendWire.link;[apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity|].
   eapply RadixBackendWire.link;[apply (@bank_trace _ _ _ R G running (node EndScan[node Gate[o]]))|].
   apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity. }
 rewrite Flag in Open;destruct (rows_ok ws);cbn [outcome].
 - exists ((1+(visits t+1))+1);split;[eapply RadixBackendWire.link;[exact Open|apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity]|lia].
 - exists ((1+(visits t+1))+(1+(drop_visits t+1)));split;[|lia].
   eapply RadixBackendWire.link;[exact Open|];eapply RadixBackendWire.link;[apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity|].
   eapply RadixBackendWire.link;[apply (@discard_bank _ _ _ R G (node EmitZero[o]))|apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity].
Qed.

Theorem bank_gate {A:Set} ws t h (o:RAMPortGraph.term symbol A) : regular h t ->
 NetWords.words t=map stream ws++repeat Blank (2^h-length ws) ->
 exists d,RAMPortTrace.path pos tab (entry t o) d d (reply (rows_ok ws) t o) /\
 d+1=6*2^h+2*length(concat ws).
Proof. intros R E;destruct (@bank_gate_chain A ws t h o R E) as [d [P B]];exists d;auto using RadixBackendWire.physical. Qed.
Theorem bank_decision {A:Set} ws t h (o:RAMPortGraph.term symbol A) : regular h t ->
 NetWords.words t=map stream ws++repeat Blank (2^h-length ws) ->
 exists d,RAMPortTrace.path pos tab (start t o) d d (outcome (rows_ok ws) t o) /\
 d<=10*2^h+3*length(concat ws).
Proof. intros R E;destruct (@bank_decision_chain A ws t h o R E) as [d [P B]];exists d;auto using RadixBackendWire.physical. Qed.
Lemma records_four a b c d xs : records (a::b::c::d::xs)=Cell (unpack a b d) c::records xs.
Proof.
 unfold records;cbn [length].
 replace (S(S(S(S(length xs))))) with (length xs+1*4) by lia. rewrite Nat.div_add by lia.
 replace (length xs/4+1) with (S(length xs/4)) by lia.
 cbn [seq map];f_equal;rewrite <-seq_shift,map_map;apply map_ext;intro i.
 unfold RecordCodec.row,PRAMProgram.array;replace (4*S i) with (4+4*i) by lia.
 cbn [Nat.add nth];reflexivity.
Qed.
Lemma aligned_four a b c d xs : aligned (a::b::c::d::xs)=aligned xs.
Proof. unfold aligned;cbn [length];replace (S(S(S(S(length xs))))) with (length xs+1*4) by lia;now rewrite Nat.Div0.mod_add. Qed.
Definition legal_record (r:record):=exists_tag(code r).
Lemma lexical_scan ws flag : finish (fold_left advance (map short ws) (Cursor Op flag))=
 flag && aligned(map number ws) && forallb legal_record (records(map number ws)).
Proof.
 revert flag;induction ws as [ws IH] using (well_founded_induction_type (well_founded_ltof _ (@length (list bool)))).
 intros flag;destruct ws as [|a [|b [|c [|d rest]]]];try (destruct flag;reflexivity).
 all:try solve [cbn [fold_left advance map stage finish];destruct (attributes (decode(short a)));destruct flag;reflexivity].
 change (finish(fold_left advance (map short ([a;b;c;d]++rest)) (Cursor Op flag))=
 flag && aligned (number a::number b::number c::number d::map number rest) &&
 forallb legal_record (records (number a::number b::number c::number d::map number rest))).
 rewrite map_app,fold_left_app,four,IH by (unfold ltof;cbn [length];lia).
 rewrite aligned_four,records_four;cbn [forallb];unfold legal_record;cbn [code].
 destruct flag, (exists_tag (unpack (number a) (number b) (number d))), (aligned (map number rest));reflexivity.
Qed.
Theorem raw_lexical ws : rows_ok ws=aligned(map number ws) &&
 forallb legal_record (records(map number ws)).
Proof. apply lexical_scan. Qed.
Lemma framed_records k xs : framed k xs=true -> forallb legal_record xs=true.
Proof.
 rewrite <-independent_framing;unfold parallel_frame;destruct (header xs k 0);try discriminate.
 intro H;apply andb_true_iff in H as [_ G];rewrite forallb_forall in *;intros x I.
 apply In_nth_error in I as [i E];assert (L:i<length xs) by (apply nth_error_Some;congruence).
 assert (InSeq:In i (seq 0 (length xs))) by (apply in_seq;lia);specialize (G i InSeq).
 unfold local_ok in G;rewrite E in G;destruct x as [[t|] stop];[reflexivity|discriminate].
Qed.
Corollary malformed_rejected ws : rows_ok ws=false -> forall k,
 aligned(map number ws) && framed k (records(map number ws))=false.
Proof.
 rewrite raw_lexical;intros H k;destruct (aligned(map number ws));[|reflexivity].
 cbn [andb] in *;destruct(framed k (records(map number ws))) eqn:F;[|reflexivity].
 now rewrite (framed_records k _ F) in H.
Qed.

From PTSrk.ExplicitPTS Require Import NetFrontPorts RAMPortInjection.
From PTSrk.ExplicitPTS.research Require RadixFront.
Inductive host : Set:=Core (s:symbol)|Word (w:NetWords.control)|Bits (b:NetBits.state)|Failure.
Definition hd h:=Core(Data h).
Definition pol s:=match s with Core k=>pos k|Failure=>true|_=>false end.
Definition ar s:=match s with Core k=>aux k|Word k=>S (NetWords.aux k)|Bits b=>S(NetBits.argc b)|Failure=>0 end.
Definition rules c p n:=match p,n with
 |Core x,Core y=>option_map (place Core)(tab x y)
 |Core(Data h),Word w=>wrow hd Word (Core Ready) h w
 |Core(Data h),Bits b=>brow hd Word Bits (Core Ready) Failure c h b
 |Failure,Core Check=>Some(equation(node(hd NetWords.E)[])(var 0))
 |_,_=>None end.
Definition read_head s:=match s with Core(Data h)=>Some h|_=>None end.
Definition initial c bs:=RadixFront.input hd Word Bits (Core Ready) Failure (Core Check) c bs.
Definition final b t:=place Core (outcome b t (var tt)).
Lemma core_path {A:Set} c (g u:graph symbol A) d v :
 RAMPortTrace.path pos tab g d v u ->RAMPortTrace.path pol (rules c) (place Core g) d v (place Core u).
Proof.
 induction 1;[constructor|];eapply RAMPortTrace.step;[|exact IHpath].
 eapply (disjoint_round Core pos pol tab (rules c));try exact H;[intros;reflexivity|intros p n0;destruct p,n0;reflexivity].
Qed.
Lemma renamed_bank t : NetWords.wires t=[] -> @rename _ _ Core unit (lit t)=RadixFront.literal hd t.
Proof.
 unfold lit,RadixFront.literal;induction t;intro W;cbn [NetWords.wires] in W;try discriminate;
   repeat match goal with H:_++_=[] |- _=>apply app_eq_nil in H as [? ?] end;
   cbn [datum rename map];rewrite ?IHt,?IHt1,?IHt2,?IHt3 by assumption;reflexivity.
Qed.
Lemma no_wires h t : regular h t->Forall legal_leaf(NetWords.words t)->NetWords.wires t=[].
Proof.
 induction 1;intro F;[inversion F as [|? ? [->|[bs ->]]];subst;[reflexivity|]|
    cbn [NetWords.words] in F;apply Forall_app in F as [L R];cbn [NetWords.wires];now rewrite IHregular1,IHregular2].
 clear F;cbn [NetWords.wires];induction bs;cbn [NetWords.wires stream];auto.
Qed.
Theorem serial_gate c ws : 0<c -> Forall(fun w:list bool=>length w=width c (length ws)) ws ->
 exists t d,RAMPortTrace.path pol (rules c) (initial c (concat ws)) d d (final (rows_ok ws) t) /\
 NetWords.words t=map stream ws++repeat Blank (2^Nat.log2_up(length ws)-length ws) /\
 d<=(130+c)*(length(concat ws)+1).
Proof.
 intros C W;destruct(serial_bit_bank c ws C W) as [k [t [Front [Reg [E B]]]]].
 destruct (@bank_decision unit ws t _ (var tt) Reg E) as [j [Bank Work]].
 assert (Good:Forall legal_leaf (NetWords.words t)).
 { rewrite E;apply Forall_app;split;[apply Forall_map,Forall_forall;intros x _;right;eauto|
    apply Forall_forall;intros x H;apply repeat_spec in H;now left]. }
 pose proof (@core_path _ c _ _ _ _ Bank) as Gate;change (RAMPortTrace.path pol (rules c)
 (equation(node(Core Ready)[rename Core(lit t)]) (node(Core Check)[var tt])) j j (final (rows_ok ws) t)) in Gate.
 rewrite renamed_bank in Gate by (eapply no_wires;eassumption).
 exists t,(k+j);split.
 - eapply RAMPortTrace.link;[|exact Gate].
   exact (@RadixFront.prefix_path host hd Word Bits (Core Ready) Failure (Core Check) pol (rules c) c
    ar eq_refl eq_refl (fun _=>eq_refl) (fun _=>eq_refl) (fun _=>eq_refl)
    (fun _ _=>eq_refl) (fun _ _=>eq_refl) _ _ _ Front).
 - split;[exact E|];pose proof(padded_capacity(length ws)) as Cap.
   pose proof(length_uniform _ ws W) as Len.
   assert (Width:1<=width c (length ws)).
   { unfold width;pose proof(exponent_pos(length ws));nia. }
   assert (Size:length ws<=length(concat ws)).
   { rewrite Len;replace (length ws) with (length ws * 1) at 1 by lia;apply Nat.mul_le_mono_l,Width. }
   set (q:=length ws) in *;set (n:=length(concat ws)) in *;set (cap:=2^Nat.log2_up q) in *.
   clear -Cap Size Work B;rewrite !Nat.mul_add_distr_r in B |- *;lia.
Qed.
Corollary serial_reject c ws : 0<c -> Forall(fun w:list bool=>length w=width c (length ws)) ws ->
 rows_ok ws=false -> exists d,RAMPortTrace.path pol (rules c) (initial c (concat ws)) d d (RadixFront.result hd []) /\
 RadixFront.observe read_head (RadixFront.result hd [])=Some [] /\ d<=(130+c)*(length(concat ws)+1).
Proof.
 intros C W Bad;destruct (@serial_gate c ws C W) as [t [d [Run [_ Bound]]]];rewrite Bad in Run;exists d;auto.
Qed.

Definition both {A} (f:bool->list A):=f false++f true.
Lemma pick {A} (f:bool->list A) b x : In x(f b)->In x(both f).
Proof. intro I;unfold both;apply in_or_app;destruct b;auto. Qed.
Definition smalls:=both (fun a=>both(fun b=>both(fun c=>both(fun d=>both(fun e=>both(fun f=>
 both(fun g=>[Small a b c d e f g]))))))).
Lemma all_small s : In s smalls.
Proof.
 destruct s as [a b c d e f g];unfold smalls.
 apply (pick _ a),(pick _ b),(pick _ c),(pick _ d),(pick _ e),(pick _ f),(pick _ g);now left.
Qed.
Definition cursors:=flat_map (fun p=>[Cursor p false;Cursor p true]) [Op;Arg true;Arg false;End;Reserved].
Lemma all_cursors m : In m cursors.
Proof. destruct m as [[|[|]| |] [|]];cbn;tauto. Qed.
Definition core_symbols:=map Data heads ++map Visit cursors ++map Form cursors ++map Back cursors++
 map Short smalls++[Ready;Begin;EndScan;Passed true;Passed false;Inspect;Prepend false;Prepend true;Right;Join;
 Check;Gate;Drop;NextDrop;Gone;EmitZero;Proceed].
Lemma finite_core s : In s core_symbols.
Proof.
 unfold core_symbols;repeat rewrite in_app_iff;destruct s;
 try solve [left;apply in_map,all_heads|right;left;apply in_map,all_cursors|
 right;right;left;apply in_map,all_cursors|right;right;right;left;apply in_map,all_cursors|
 right;right;right;right;left;apply in_map,all_small].
 all:do 5 right;try destruct v;try destruct x;cbn;tauto.
Qed.
Definition host_symbols:=map Core core_symbols++
 map Word [Wrap;Restore;Level;Second;Gather;Odd;Twin;Return]++
 map Bits [Boundary;Remaining;Grow;NetBits.Extra;ReadExtra;Width;ReadWidth;DropN;DropR;
   Discard;More;Group;Marks;ReadGroup;DropMarks]++[Failure].
Theorem finite_host s : In s host_symbols.
Proof.
 unfold host_symbols;repeat rewrite in_app_iff;destruct s as [s|w|b|].
 - left;apply in_map,finite_core.
 - right;left;apply in_map;destruct w;cbn;tauto.
 - right;right;left;apply in_map;destruct b;cbn;tauto.
 - right;right;right;now left.
Qed.
From PTSrk.ExplicitPTS Require Import PRAMPortSignature.
Lemma inherited c x y : rules c (Core x) (Core y)=option_map (place Core)(tab x y).
Proof. destruct x,y;reflexivity. Qed.
Theorem host_signature c : rules_well_formed pol ar (rules c) (9+c).
Proof.
 intros p n rhs T;destruct p as [x|ww|bb|],n as [y|k|b|];try discriminate.
 - rewrite inherited in T;destruct (tab x y) as [g|] eqn:R;try discriminate;inversion T;subst.
   destruct (embedded Core pos pol aux ar tab 4 x y g (fun _=>eq_refl) (fun _=>eq_refl) signature R)
     as [P [N [W [D [A B]]]]];repeat split;auto;lia.
 - destruct x;try discriminate;destruct (@valid_word host hd Word (Core Ready) Failure ar (fun _=>eq_refl)
     (fun _=>ltac:(cbn;lia)) eq_refl eq_refl h k rhs T) as [W [D [A B]]];repeat split;auto;lia.
 - destruct x;try discriminate;destruct (@valid_bit host hd Word Bits (Core Ready) Failure ar (fun _=>eq_refl)
     (fun _=>ltac:(cbn;lia)) (fun _=>ltac:(cbn;lia)) eq_refl eq_refl c h b rhs T)
     as [W [D [A B]]];repeat split;auto;lia.
 - destruct x;discriminate.
 - destruct y;try discriminate;inversion T;subst;repeat split;try reflexivity;cbn;lia.
Qed.
From PTSrk.ExplicitPTS Require Import RAMScope.
From PTSrk.ExplicitPTS.research Require RadixFile.
Theorem rejected_checkers ws : rows_ok ws=false ->
 (aligned(map number ws) && RAMScope.accepts (records(map number ws)))=false /\
 RadixFile.check_words (map number ws)=false.
Proof.
 intro Bad;pose proof(malformed_rejected ws Bad Framing.claim) as Tree;
 pose proof(malformed_rejected ws Bad Framing.library) as File.
 unfold RadixFile.check_words,RadixFile.from_words,RAMScope.accepts,RAMScope.decode.
 destruct (aligned(map number ws));[|auto];cbn [andb] in *;now rewrite Tree,File.
Qed.
Theorem serial_bad_length c bs : 0<c -> (forall q,length bs<>Serial.bits c q) ->
 exists d,RAMPortTrace.path pol (rules c) (initial c bs) d d (RadixFront.result hd []) /\
 RadixFront.observe read_head (RadixFront.result hd [])=Some [] /\ d<=(31+4*c)*(length bs+2).
Proof.
 exact (@RadixFront.impossible_length host hd Word Bits (Core Ready) Failure (Core Check) pol (rules c) c
   ar eq_refl eq_refl (fun _=>eq_refl) (fun _=>eq_refl) (fun _=>eq_refl)
   (fun _ _=>eq_refl) (fun _ _=>eq_refl) eq_refl eq_refl eq_refl read_head (fun _=>eq_refl) bs).
Qed.
Print Assumptions rejected_checkers.
Print Assumptions serial_bad_length.
Print Assumptions host_signature.
Print Assumptions signature.
Print Assumptions bank_decision.
Print Assumptions raw_lexical.
Print Assumptions malformed_rejected.
Print Assumptions serial_gate.
Print Assumptions serial_reject.
Print Assumptions finite_host.
