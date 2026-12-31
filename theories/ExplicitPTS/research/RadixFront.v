From Stdlib Require Import Arith.PeanoNat Lists.List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetFrontRates NetBitVerdict NetUniform
 Serial RAMPortGraph RAMPortTrace PRAMPortData NetFrontPorts.
From PTSrk.ExplicitPTS.research Require Import RadixWork.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.

Lemma front_budget c factor degree : 0<c -> exists C, forall q prefix span work,
 let n:=Serial.bits c q in let ell:=NetBits.exponent q in
 prefix<=(100+c)*(n+1) -> span<=factor*ell^degree -> work<=factor*(q+1)*ell^2 ->
 prefix+span<=C*(n+1) /\ prefix+work<=C*(n+1)*Nat.log2_up(n+2).
Proof.
  intro Pos;destruct (absorb_power degree) as [D Bound].
  exists (100+c+factor*D+2*factor).
  intros q s r v n ell S T W.
  pose proof (NetBits.exponent_pos q) as L;fold ell in L.
  pose proof (NetBits.ex_bound q) as [Low High];fold ell in Low,High.
  pose proof (word_count_le_bits c q Pos) as Q;fold n in Q.
  specialize (Bound (Nat.pred ell));replace (Nat.pred ell+1) with ell in Bound by lia.
  assert (Poly:ell^degree<=D*(n+1)) by (eapply Nat.le_trans;[exact Bound|apply Nat.mul_le_mono_l;lia]).
  assert (Log:ell<=Nat.log2_up(n+2)) by (unfold ell,NetBits.exponent;apply Nat.log2_up_le_mono;lia).
  pose proof (serial_padding c q Pos) as P;fold ell n in P.
  assert (Budget:(q+1)*ell^2<=2*(n+1)*Nat.log2_up(n+2)).
  { replace ((q+1)*ell^2) with (((q+1)*ell)*ell) by (cbn [Nat.pow];nia).
    now apply Nat.mul_le_mono. }
  split;[nia|].
  assert (V:v<=factor*(2*(n+1)*Nat.log2_up(n+2))).
  { eapply Nat.le_trans;[exact W|];rewrite <-Nat.mul_assoc;now apply Nat.mul_le_mono_l. }
  assert (A:(100+c)*(n+1)<=(100+c)*(n+1)*Nat.log2_up(n+2)) by nia.
  nia.
Qed.

Section Host.
Context {label:Set} (D:NetWords.head->label) (W:NetWords.control->label)
 (B:NetBits.state->label) (value fail enter:label)
 (positive:label->bool) (rules:label->label->option(graph@{Set Set Set Set} label nat)).
Variable c:nat.
Variable arity : label->nat.
Hypothesis ar_value : arity value=1.
Hypothesis ar_fail : arity fail=0.
(** These are equations for the installed reader and rejection rules.
    The value/entry pair is reserved for the word-bank backend. *)
Hypothesis pos_data : forall h, positive (D h)=true.
Hypothesis neg_word : forall k, positive (W k)=false.
Hypothesis neg_bits : forall s, positive (B s)=false.
Hypothesis rows_words : forall h k, rules (D h) (W k)=wrow D W value h k.
Hypothesis rows_bits : forall h s, rules (D h) (B s)=brow D W B value fail c h s.
Hypothesis pos_fail : positive fail=true.
Hypothesis neg_enter : positive enter=false.
Hypothesis fail_row : rules fail enter = Some(equation (node (D E) []) (var 0)).
Variable head_at : label->option NetWords.head.
Hypothesis decode_data : forall h, head_at (D h)=Some h.

Definition entry : term label Datatypes.unit := node enter [var tt].
Definition literal (t:NetWords.tree) : term label Datatypes.unit := datum D (fun _=>var tt) t.
Definition state (p:NetBits.conf) := body D (fun _=>var tt) (bit_frame W B value fail p) entry.
Definition input bits := state(boundary_state c 0 bits []).
Definition bank t := equation (node value [literal t]) entry.
Definition result out := equation (literal (stream out)) (var tt).
Fixpoint read_word {A:Type} (t:term label A) : option(list bool) :=
 match t with node k []=>match head_at k with Some E=>Some []|_=>None end
 |node k [r]=>match head_at k with Some(Digit b)=>option_map (cons b) (read_word r)|_=>None end
 |_=>None end.
Definition observe (g:graph label Datatypes.unit) :=
 match g with equation t (var _)=>read_word t|_=>None end.
Lemma wire_readback out : observe (result out)=Some out.
Proof. unfold observe,result,literal;induction out;cbn [stream datum read_word];rewrite decode_data;[reflexivity|now rewrite IHout]. Qed.


Theorem prefix_path d p q : NetBits.run c d p q -> RAMPortTrace.path positive rules (state p) d d (state q).
Proof. apply (NetFrontPorts.serial_bits D W B value fail arity positive rules ar_value ar_fail pos_data neg_word neg_bits c rows_words rows_bits). Qed.
Lemma fail_readback : RAMPortTrace.path positive rules (state Rejected) 1 1 (result []).
Proof.
  apply RAMPortTrace.one,firing;unfold state,entry,result,literal.
  cbn [bit_frame body encounter];rewrite pos_fail,neg_enter,fail_row;reflexivity.
Qed.

Definition language (accept:list nat->bool) bs :=
 exists ws, concat ws=bs /\ Forall (fun w:list bool=>length w=width c (length ws)) ws /\ accept(map number ws)=true.

(** This is the contract required of the backend on the reader's actual
    connected graph. Its sole entry wire is not reattached or relabelled. *)
Definition backend (accept:list nat->bool) factor degree :=
 forall (ws:list(list bool)) (t:NetWords.tree), let q:=length ws in let ell:=NetBits.exponent q in
 Forall (fun w:list bool=>length w=width c q) ws ->
 regular (Nat.log2_up q) t ->
 NetWords.words t=map stream ws++repeat Blank (2^(Nat.log2_up q)-q) ->
 exists out r v,RAMPortTrace.path positive rules (bank t) r v (result out) /\
   number out=Nat.b2n (accept(map number ws)) /\ r<=factor*ell^degree /\ v<=factor*(q+1)*ell^2.

Lemma split_uniform ws k : Forall (fun w:list bool=>length w=k) ws ->
 chunks (length ws) k (concat ws)=ws.
Proof.
 induction 1;[reflexivity|]. cbn [length concat chunks].
 rewrite <-H,firstn_app,skipn_app,firstn_all,skipn_all,Nat.sub_diag;cbn;rewrite app_nil_r,H,IHForall;reflexivity.
Qed.
Lemma unique_words ws vs : 2<=c -> concat ws=concat vs ->
 Forall(fun w:list bool=>length w=width c (length ws)) ws ->
 Forall(fun w:list bool=>length w=width c (length vs)) vs -> ws=vs.
Proof.
  intros C E X Y;pose proof (length_uniform _ ws X) as L;pose proof (length_uniform _ vs Y) as R.
  change (length(concat ws)=Serial.bits c (length ws)) in L;change (length(concat vs)=Serial.bits c (length vs)) in R;rewrite E in L;assert (N:length ws=length vs).
  { destruct (Nat.lt_trichotomy (length ws) (length vs)) as [S|[S|S]];[|assumption|];
    [pose proof (length_gap _ _ _ C S)|pose proof (length_gap _ _ _ C S)];lia. }
  rewrite <-(split_uniform X),<-(split_uniform Y) at 1;now rewrite E,N.
Qed.

(** The reader emits the wired zero verdict on impossible lengths, without
    invoking the backend. A successful boundary enters exactly [bank t]. *)
Theorem impossible_length bs : 0<c -> (forall q,length bs<>Serial.bits c q) ->
 exists d,RAMPortTrace.path positive rules (input bs) d d (result []) /\
   observe(result [])=Some [] /\ d<=(31+4*c)*(length bs+2).
Proof.
  intros C Bad;destruct (serial_bit_reject c bs C Bad) as [r [Go Bnd]].
  exists (r+1);split;[eapply RAMPortTrace.link;[apply prefix_path;exact Go|exact fail_readback]|].
  split;[apply wire_readback|nia].
Qed.

Theorem serial_from_backend accept factor degree : 2<=c -> backend accept factor degree ->
 exists K,forall bs,exists out d v,
 RAMPortTrace.path positive rules (input bs) d v (result out) /\ observe (result out)=Some out /\
 (number out=0 \/ number out=1) /\ (number out=1 <-> language accept bs) /\
 d<=K*(length bs+1) /\ v<=K*(length bs+1)*Nat.log2_up(length bs+2).
Proof.
  intros C Run;destruct (@front_budget c factor degree ltac:(lia)) as [k Cost].
  exists (k+2*(31+4*c));intro bs;destruct (bracket c (length bs) ltac:(lia)) as [q [Lo Hi]].
  destruct (Nat.eq_dec (length bs) (Serial.bits c q)) as [Eq|Bad].
  - set (ws:=chunks q (width c q) bs).
    destruct (@chunk_spec q (width c q) bs Eq) as [In [Count Width]];fold ws in In,Count,Width.
    assert (F:Forall (fun w:list bool=>length w=width c (length ws)) ws) by now rewrite Count.
    destruct (serial_bit_bank c ws ltac:(lia) F) as [a [t [Prefix [Reg [Data Work]]]]].
    destruct (Run ws t F Reg Data) as [out [r [v [Bank [Verdict [Time Charge]]]]]].
    exists out,(a+r),(a+v);split.
    + rewrite <-In;eapply RAMPortTrace.link;[apply prefix_path;exact Prefix|exact Bank].
    + split;[apply wire_readback|];rewrite Verdict;split.
      * destruct (accept (map number ws));cbn;auto.
      * split.
        -- split.
           ++ intro E;exists ws;repeat split;auto;destruct (accept (map number ws));cbn in E;congruence.
           ++ intros [ys [Y [Widths V]]];assert (ws=ys) by (apply unique_words;congruence).
              now subst ys;rewrite V.
        -- rewrite Count in Time,Charge;rewrite In,Eq in Work;destruct (Cost q a r v Work Time Charge) as [S T].
           rewrite <-Eq in S,T;split;[eapply Nat.le_trans;[exact S|apply Nat.mul_le_mono_r;lia]|
             eapply Nat.le_trans;[exact T|apply Nat.mul_le_mono_r,Nat.mul_le_mono_r;lia]].
  - assert (No:forall k,length bs<>Serial.bits c k).
    { intros j;destruct (Nat.le_gt_cases j q).
      - pose proof (NetBitVerdict.monotone_bits c j q H);lia.
      - pose proof (NetBitVerdict.monotone_bits c (S q) j H);lia. }
    destruct (@impossible_length bs ltac:(lia) No) as [d [Path [Read Size]]].
    exists [],d,d;split;[exact Path|split;[exact Read|]];cbn [number];split;[auto|];split.
    + split;[discriminate|intros [ws [E [Widths _]]];exfalso;apply (No (length ws));rewrite <-E;now apply length_uniform].
    + assert (L:0<Nat.log2_up(length bs+2)) by (apply Nat.log2_up_pos;lia).
      split;nia.
Qed.
End Host.

Print Assumptions prefix_path.
Print Assumptions impossible_length.
Print Assumptions serial_from_backend.

(** A finite host can install these tables by disjoint sum with its backend
    alphabet. Its [Ready,Begin] row is the first backend interaction. *)
Section Extension.
Variable X:Set.
Inductive symbol : Set :=
| Data (h:NetWords.head) | Word (k:NetWords.control) | Bit (s:NetBits.state)
| Ready | Failed | Begin | Extra (s:X).
Definition labels (extra:list X) : list symbol :=
 map Data [E;NetWords.B;Digit false;Digit true;L;C;F;KL;KR;KD] ++
 map Word [Wrap;Restore;Level;Second;Gather;Odd;Twin;Return] ++
 map Bit [Boundary;Remaining;Grow;NetBits.Extra;ReadExtra;Width;ReadWidth;DropN;DropR;
   Discard;More;Group;Marks;ReadGroup;DropMarks] ++ [Ready;Failed;Begin] ++ map Extra extra.
Lemma finite extra : (forall x,In x extra) -> forall s,In s (labels extra).
Proof.
  intros Names [hd|wd|bs| | | |x];unfold labels;repeat rewrite in_app_iff;
    try solve [left;apply in_map;destruct hd as [| |[|]| | | | | |];cbn;tauto
              |right;left;apply in_map;destruct wd;cbn;tauto
              |right;right;left;apply in_map;destruct bs;cbn;tauto
              |right;right;right;left;cbn;tauto
              |right;right;right;right;apply in_map,Names].
Qed.
Definition project (s:symbol) := match s with Data h=>Some h|_=>None end.
Definition polarity (p:X->bool) s :=
 match s with Data _|Ready|Failed=>true | Extra x=>p x | _=>false end.
Definition aux (ar:X->nat) s :=
 match s with Data h=>NetWords.arity h | Word k=>S (NetWords.aux k)
 | Bit b=>S (NetBits.argc b) | Ready|Begin=>1 | Failed=>0 | Extra x=>ar x end.
Definition table c (other:symbol->symbol->option(graph@{Set Set Set Set} symbol nat)) p n :=
 match p,n with
 | Data h,Word k=>wrow Data Word Ready h k
 | Data h,Bit s=>brow Data Word Bit Ready Failed c h s
 | Failed,Begin=>Some(equation (node (Data E) []) (var 0))
 | _,_=>other p n end.

Theorem finite_extension_serial (names:list X) (p:X->bool) (ar:X->nat) other c accept factor degree :
 (forall x,In x names) -> 2<=c ->
 backend Data Ready Begin (polarity p) (table c other) c accept factor degree ->
 (forall s,In s (labels names)) /\ exists K,forall bs,exists out d v,
 RAMPortTrace.path (polarity p) (table c other) (input Data Word Bit Ready Failed Begin c bs) d v (result Data out) /\
 observe project (result Data out)=Some out /\
 (number out=0 \/ number out=1) /\ (number out=1 <-> language c accept bs) /\
 d<=K*(length bs+1) /\ v<=K*(length bs+1)*Nat.log2_up(length bs+2).
Proof.
 intros Names C Run;split;[now apply finite|].
 exact (@serial_from_backend symbol Data Word Bit Ready Failed Begin (polarity p) (table c other) c
   (aux ar) eq_refl eq_refl (fun _=>eq_refl) (fun _=>eq_refl) (fun _=>eq_refl)
   (fun _ _=>eq_refl) (fun _ _=>eq_refl) eq_refl eq_refl eq_refl project
   (fun _=>eq_refl) accept factor degree C Run).
Qed.
End Extension.
Print Assumptions finite_extension_serial.
