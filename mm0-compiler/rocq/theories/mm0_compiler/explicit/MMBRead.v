From Stdlib Require Import List NArith PeanoNat Bool Lia.
From PTSrk.MM0Compiler.Explicit Require PhysicalRelease Release Mixed ConversionWire.
Import ListNotations.

(** Random access is a primitive of the RAM cost model. Even overlapping
    offsets address the same input. A checked span uses half-open bounds. *)
Record image := Image { extent:nat; at_byte:nat->N }.
Definition view m at_ n := map (at_byte m) (seq at_ n).
Definition span m at_ n := if at_+n<=?extent m then Some (view m at_ n) else None.
Theorem span_offset m p n bs : span m p n=Some bs ->
  p+n<=extent m /\ length bs=n /\ forall i,i<n->nth_error bs i=Some (at_byte m (p+i)).
Proof. unfold span,view;destruct (Nat.leb_spec0 (p+n) (extent m));try discriminate.
  intros [= <-];rewrite length_map,length_seq;repeat split;auto.
  intros i L;rewrite nth_error_map,nth_error_seq,(proj2 (Nat.ltb_lt _ _) L);reflexivity. Qed.
Definition le := fold_right (fun b n:N=>(b+256*n)%N) 0%N.
Definition u m p n := N.to_nat (le (view m p n)).
Definition width b := if b <? 64 then 0 else if b <? 128 then 1 else if b <? 192 then 2 else 4.
Definition command m p stop : option (PhysicalRelease.word*nat) :=
  let b:=N.to_nat (at_byte m p) in let w:=width b in let q:=S p+w in
  if (b<?256) && (q<=?stop) && (stop<=?extent m) then
    Some ((b,map N.to_nat (view m (S p) w)),q) else None.
Lemma command_span m p stop w q : command m p stop=Some(w,q) ->
  q=p+length (PhysicalRelease.spell w) /\ p<q /\ q<=stop /\ stop<=extent m /\
  PhysicalRelease.spell w=map N.to_nat (view m p (q-p)).
Proof. unfold command;set (b:=N.to_nat _) in *;set (k:=width b).
  destruct ((_ && _) && _) eqn:B;try discriminate;intros [= <- <-].
  apply andb_true_iff in B as [B E];apply andb_true_iff in B as [_ Q].
  apply Nat.leb_le in E,Q;replace (S p+k-p) with (S k) by lia.
  cbn [PhysicalRelease.spell fst snd List.length];unfold view;cbn [seq map].
  rewrite !length_map,length_seq;repeat split;try lia;try reflexivity. replace (S (p+k)-p) with (S k) by lia;reflexivity.
Qed.
Lemma numeric_le xs : PhysicalRelease.little (map N.to_nat xs)=N.to_nat (le xs).
Proof. induction xs;[reflexivity|];cbn [le map fold_right PhysicalRelease.little] in *.
  rewrite N2Nat.inj_add,N2Nat.inj_mul,IHxs;reflexivity. Qed.
Theorem operand m p bound w q : command m p bound=Some(w,q) ->
  PhysicalRelease.decode w=N.to_nat (at_byte m p) mod 64+
      64*u m (S p) (width (N.to_nat (at_byte m p))).
Proof. unfold command;destruct (_ && _);try discriminate;intros [= <- <-].
  unfold PhysicalRelease.decode,u;cbn [fst snd];now rewrite numeric_le. Qed.

Fixpoint scan m fuel p stop : option (list PhysicalRelease.word*nat) :=
  match fuel with 0=>None |S f=>match command m p stop with None=>None|Some(w,q)=>
  if Nat.eqb (fst w mod 64) 0 then if Nat.eqb (PhysicalRelease.little (snd w)) 0 then Some([],q) else None
  else option_map (fun '(ws,r)=>(w::ws,r)) (scan m f q stop) end end.
Lemma scan_charge m f p stop ws q : scan m f p stop=Some(ws,q) ->
  p+length (flat_map PhysicalRelease.spell ws)<q /\ q<=stop.
Proof. revert p ws q;induction f;intros p ws q;cbn [scan];[discriminate|].
  destruct (command m p stop) as [[w j]|] eqn:C;try discriminate.
  destruct (command_span _ _ _ _ _ C) as [L [J [K _]]].
  destruct (fst w mod 64 =? 0);[destruct (PhysicalRelease.little (snd w) =? 0);intros H;inversion H;subst ws q;cbn [flat_map length];lia|].
  destruct (scan m f j stop) as [[xs i]|] eqn:R;intros H;inversion H;subst ws q.
  specialize (IHf _ _ _ R);cbn [flat_map];rewrite length_app;lia.
Qed.
Fixpoint seek m fuel p stop acc := match fuel with 0=>None |S f=>
  match command m p stop with None=>None|Some(w,q)=>if Nat.eqb (fst w mod 64) 0 then
    if Nat.eqb (PhysicalRelease.little (snd w)) 0 then Some(rev_append acc [],q) else None
  else seek m f q stop (w::acc) end end.
Lemma seek_scan m f p stop acc : seek m f p stop acc=
  option_map (fun '(ws,q)=>(rev_append acc ws,q)) (scan m f p stop).
Proof. revert p acc;induction f;intros;[reflexivity|];cbn [seek scan].
 destruct (command m p stop) as [[w q]|];[|reflexivity].
 destruct (fst w mod 64=?0);[destruct (_ =? 0);reflexivity|].
 rewrite IHf;destruct (scan m f q stop) as [[ws r]|];reflexivity.
Qed.
Definition scan_stream m f p stop:=seek m f p stop [].
Lemma scan_same m f p stop : scan_stream m f p stop=scan m f p stop.
Proof. unfold scan_stream;rewrite seek_scan;destruct (scan m f p stop) as [[ws q]|];reflexivity. Qed.
Definition program m p stop := match scan_stream m (stop-p) p stop with
 | Some(ws,q)=>if q=?stop then Some ws else None |None=>None end.
Theorem exact_program m p stop ws : program m p stop=Some ws ->
  exists fuel,scan m fuel p stop=Some(ws,stop) /\
    length ws <= length (flat_map PhysicalRelease.spell ws) /\
    p+length (flat_map PhysicalRelease.spell ws)<stop.
Proof. unfold program;rewrite scan_same;destruct (scan m (stop-p) p stop) as [[xs q]|] eqn:E;try discriminate.
  destruct (Nat.eqb_spec q stop);try discriminate;subst;intros [= <-];exists (stop-p).
  split;[exact E|];split;[apply PhysicalRelease.span_covers|exact (proj1 (scan_charge _ _ _ _ _ _ E))].
Qed.
Definition tokens := map PhysicalRelease.decode.
Record header := Header { sorts:nat; ops:nat; laws:nat; op_table:nat; law_table:nat; proof:nat }.
Definition directory m :=
  let h:=Header (u m 5 1) (u m 8 4) (u m 12 4) (u m 16 4) (u m 20 4) (u m 24 4) in
  if (40<=?extent m) && (le (view m 0 4)=?1110461773)%N && (u m 4 1=?1) &&
     (40+sorts h<=?extent m) && (op_table h+8*ops h<=?extent m) &&
     (law_table h+8*laws h<=?extent m) && (proof h<=?extent m)
  then Some h else None.
Record table_entry := Entry { arity:nat; flags:nat; address:nat }.
Definition descriptor (v:N) : option N :=
  let deps:=(v mod 2^56)%N in if (deps <? 2^55)%N then Some (deps*256 + v/2^56)%N else None.
Fixpoint descriptors m p n := match n with
| 0=>Some [] | S k=>match descriptor (le (view m p 8)), descriptors m (p+8) k with
  | Some d,Some rest=>Some(d::rest) | _,_=>None end end.
Definition table m base count i :=
  let pos:=base+8*i in
  if (i<?count) && (pos+8<=?extent m) then
    Some (Entry (u m pos 2) (u m (pos+2) 2) (u m (pos+4) 4))
  else None.
Theorem earlier_table m base n i t : table m base n i=Some t ->
  i<n /\ base+8*i+8<=extent m /\ address t=u m (base+8*i+4) 4.
Proof. unfold table;destruct (_ && _) eqn:B;try discriminate.
  apply andb_true_iff in B as [A B];apply Nat.ltb_lt in A;apply Nat.leb_le in B.
  intros [= <-];auto. Qed.

(** These are the fields transmitted for the selected public prefix, before
    typed proof replay. Definition/axiom proof streams are authenticated by
    the stock source verifier. Their declaration unifiers supply the rows. *)
Record row := Row { leading:PhysicalRelease.word; kind:nat; args:list N; result:option N; schema:option (list nat);
                     commands:option (list PhysicalRelease.word) }.
Definition body m p := option_map (fun '(ws,_)=>tokens ws) (scan_stream m (extent m-p) p (extent m)).
Definition row_at m h s o a k begin finish lead : option row :=
  if k=?4 then
    if (s<?sorts h) && (begin=?finish) then Some (Row lead k [] (Some (at_byte m (40+s))) None None) else None
  else let op:=(k=?5)||(k=?13) in let ax:=(k=?2) in
    if negb (op||ax||(k=?6)||(k=?14)) then None else
    match (if op then table m (op_table h) (ops h) o else table m (law_table h) (laws h) a) with
    |None=>None|Some t=>let d:=address t in let n:=arity t in let u:=d+8*n in
    if negb (u<=?extent m) then None else match descriptors m d n with None=>None|Some ds=>
    if op then
      if (256<=?flags t)||(extent m<?u+8) then None else
      match descriptor (le (view m u 8)) with None=>None|Some z=>
      if negb ((z mod 256 =? N.of_nat (flags t mod 128))%N) then None else
      if 128<=?flags t then option_map (fun us=>Row lead k ds (Some z) (Some us) None) (body m (u+8))
      else if (k=?5)&&(begin=?finish) then Some (Row lead k ds (Some z) None None) else None end
    else match body m u with None=>None|Some us=>
      if ax then Some (Row lead k ds None (Some us) None)
      else option_map (fun ws=>Row lead k ds None (Some us) (Some ws)) (program m begin finish) end
    end end.
Fixpoint rows m h fuel s o a p := match fuel with
| 0=>if (p+5<=?extent m)&&(at_byte m p=?0)%N then Some [] else None
| S f=>let stop:=extent m-4 in
  match command m p stop with None=>None | Some(w,j)=>
  let k:=fst w mod 64 in let q:=p+PhysicalRelease.little (snd w) in
  if (j<=?q)&&(q<=?stop) then match row_at m h s o a k j q w with
    | None=>None |Some r=>option_map (cons r)
      (rows m h f (if k=?4 then S s else s) (if (k=?5)||(k=?13) then S o else o)
        (if (k=?2)||(k=?6)||(k=?14) then S a else a) q) end else None end end.
Definition read m := match directory m with None=>None|Some h=>
   rows m h (sorts h+ops h+laws h) 0 0 0 (proof h) end.
Print Assumptions span_offset.
Print Assumptions operand.
Print Assumptions exact_program.
Print Assumptions earlier_table.

(** The reserved bit separates the 55 dependency positions from the sort
    and bound flag. Packing uses precisely the 63-bit XPR7 field. *)
Theorem descriptor_fields deps high : (deps<2^55)%N -> (high<256)%N ->
  descriptor (deps+high*2^56)=Some (deps*256+high)%N /\ (deps*256+high<2^63)%N.
Proof. intros D H;unfold descriptor.
  rewrite N.mod_add,N.div_add by discriminate.
  rewrite N.mod_small,N.div_small by (change (deps<72057594037927936)%N;lia).
  rewrite (proj2 (N.ltb_lt _ _) D),N.add_0_l;split;[reflexivity|].
  change (deps<36028797018963968)%N in D;change (deps*256+high<9223372036854775808)%N;lia.
Qed.
Definition action op arg := match op with
| 16=>Some (Mixed.term false arg) |17=>Some (Mixed.term true arg) |18=>Some (Mixed.ref arg)
| 19=>Some (Mixed.dummy arg) |20=>Some (Mixed.invoke false arg) |21=>Some (Mixed.invoke true arg)
| _=>if arg=?0 then match op with 22=>Some Mixed.hyp |23=>Some Mixed.cast
  |24=>Some Mixed.refl |25=>Some Mixed.sym |26=>Some Mixed.cong |27=>Some Mixed.unfold_
  |28=>Some Mixed.cut |30=>Some Mixed.store |31=>Some Mixed.save |_=>None end else None end.
Definition instruction (w:PhysicalRelease.word) := action (fst w mod 64) (PhysicalRelease.little (snd w)).
Lemma action_sound op arg c : action op arg=Some c -> op+64*arg=Release.word c.
Proof.
  do 32 (destruct op as [|op];[solve [cbn [action];try destruct (Nat.eqb_spec arg 0);
    intro E;inversion E;subst;cbn [Release.word];lia]|]).
  cbn [action];destruct (arg=?0);discriminate.
Qed.
Lemma action_word c : action (Release.word c mod 64) (Release.word c/64)=Some c.
Proof. destruct c as [k i|i|i| |k i| | | | | | | | ];try destruct k;cbn [Release.word];
    try reflexivity;rewrite (Nat.mul_comm 64 i),Nat.mod_add,Nat.div_add by lia;
    replace (_/64) with 0 by reflexivity;reflexivity.
Qed.
Lemma instruction_exact w c : instruction w=Some c <-> PhysicalRelease.decode w=Release.word c.
Proof. unfold instruction,PhysicalRelease.decode;split;[apply action_sound|].
  set (op:=fst w mod 64);set (a:=PhysicalRelease.little (snd w)).
  assert (B:op<64) by (apply Nat.mod_upper_bound;lia).
  intro E;pose proof (action_word c) as H;rewrite <-E,(Nat.mul_comm 64 a),Nat.mod_add,Nat.div_add,
    Nat.mod_small,Nat.div_small in H by lia;exact H.
Qed.
Fixpoint instructions ws := match ws with []=>Some []|w::rest=>
  match instruction w,instructions rest with Some c,Some cs=>Some(c::cs)|_,_=>None end end.
Theorem program_decodes ws cs : instructions ws=Some cs <-> map Release.word cs=tokens ws.
Proof. revert cs;induction ws as [|w ws IH];intros [|c cs];cbn [instructions tokens map].
  - easy.
  - split;discriminate.
  - destruct (instruction w),(instructions ws);split;discriminate.
  - split.
    + destruct (instruction w) eqn:W,(instructions ws) eqn:S';intros E;inversion E;subst.
      apply instruction_exact in W;rewrite W,(proj1 (IH cs) eq_refl);reflexivity.
    + intros [= E T];rewrite (proj2 (instruction_exact _ _) (eq_sym E)),(proj2 (IH _) T);reflexivity.
Qed.
Definition annotate (ws:list PhysicalRelease.word) (actions:list ConversionWire.action) :=
  if length ws=?length actions then Some (combine (tokens ws) actions) else None.
Theorem annotated_aligned ws acts xs k ds us g head frame :
  annotate ws acts=Some xs ->
  PhysicalRelease.aligned (PhysicalRelease.Packet (ConversionWire.assertion k ds us (Some(xs,g))) head frame ws).
Proof. unfold annotate;destruct (Nat.eqb_spec (length ws) (length acts));try discriminate;intros [= <-].
  unfold PhysicalRelease.aligned;cbn [PhysicalRelease.decoded PhysicalRelease.commands PhysicalRelease.proof_code].
  unfold tokens;revert acts e;induction ws as [|w ws IHws];intros [|a acts] E;cbn in E;try discriminate;cbn [map combine];auto.
  f_equal;apply IHws;lia.
Qed.
Print Assumptions descriptor_fields.
Print Assumptions program_decodes.
Print Assumptions annotated_aligned.

(** Relocating a span preserves the values read at every offset inside it.
    Different declaration pointers may name overlapping parts of that span. *)
Definition window m p m' p' n := forall i,i<n->at_byte m (p+i)=at_byte m' (p'+i).
Lemma window_at m p m' p' n i k : window m p m' p' n -> i+k<=n ->
 window m (p+i) m' (p'+i) k.
Proof. unfold window;intros W L j J;rewrite <-!Nat.add_assoc;apply W;lia. Qed.
Lemma window_view m p m' p' n : window m p m' p' n -> view m p n=view m' p' n.
Proof. revert p p';induction n;intros p p' W;[reflexivity|].
 cbn [view seq map];f_equal;[specialize (W 0 ltac:(lia));now rewrite !Nat.add_0_r in W|].
 apply IHn;unfold window in *;intros i I;specialize (W (S i) ltac:(lia));now rewrite !Nat.add_succ_r in W.
Qed.
Lemma window_command m p m' p' n w q :
 window m p m' p' n -> p'+n<=extent m' -> command m p (p+n)=Some(w,q) ->
 command m' p' (p'+n)=Some(w,p'+(q-p)).
Proof. intros W B C.
 destruct (command_span _ _ _ _ _ C) as [L [M [Q _]]];assert (N:0<n) by lia.
 pose proof (W 0 N) as Z;rewrite !Nat.add_0_r in Z.
 unfold command in C|-*;rewrite <-Z.
 remember (width (N.to_nat (at_byte m p))) as k;remember (N.to_nat (at_byte m p)) as b.
 destruct (_ && _ && _) eqn:T in C;try discriminate;inversion C;subst w q.
 apply andb_true_iff in T as [T _];apply andb_true_iff in T as [K _].
 rewrite K,(proj2 (Nat.leb_le (S p'+k) (p'+n)) ltac:(lia)),(proj2 (Nat.leb_le _ _) B);cbn [andb].
 replace (S p) with (p+1) by lia;replace (S p') with (p'+1) by lia.
 rewrite <- (window_view m (p+1) m' (p'+1) k (window_at m p m' p' n 1 k W ltac:(lia))).
 f_equal;f_equal;lia. Qed.
Lemma scan_relocated f m p m' p' n ws q :
 window m p m' p' n -> p'+n<=extent m' -> scan m f p (p+n)=Some(ws,q) ->
 scan m' f p' (p'+n)=Some(ws,p'+(q-p)).
Proof. revert p p' n ws q;induction f;intros p p' n ws q W B H;[discriminate|].
 cbn [scan] in H|-*;destruct (command m p (p+n)) as [[w j]|] eqn:C;try discriminate.
 rewrite (window_command _ _ _ _ _ _ _ W B C).
 destruct (fst w mod 64=?0);[destruct (PhysicalRelease.little (snd w)=?0);congruence|].
 destruct (scan m f j (p+n)) as [[vs z]|] eqn:R;try discriminate;inversion H;subst.
 destruct (command_span _ _ _ _ _ C) as [_ [J [K _]]].
 set (d:=j-p);set (rem:=n-d).
 assert (A:j+rem=p+n) by (unfold rem,d;lia).
 assert (D:p'+d+rem=p'+n) by (unfold rem,d;lia).
 assert (W':window m j m' (p'+d) rem).
 { replace j with (p+d) by (unfold d;lia);apply (window_at _ _ _ _ _ _ _ W);unfold rem,d;lia. }
 rewrite <-A in R;rewrite <-D;rewrite (IHf _ _ _ _ _ W' ltac:(lia) R).
 destruct (scan_charge _ _ _ _ _ _ R) as [U _];cbn;f_equal;f_equal;unfold d;lia. Qed.
Theorem relocated_program m p m' p' n ws :
 window m p m' p' n -> p'+n<=extent m' -> program m p (p+n)=Some ws ->
 program m' p' (p'+n)=Some ws.
Proof. intros W B;unfold program;rewrite !scan_same.
 replace (p+n-p) with n by lia;replace (p'+n-p') with n by lia.
 destruct (scan m n p (p+n)) as [[vs z]|] eqn:R;try discriminate.
 destruct (Nat.eqb_spec z (p+n));try discriminate;subst z;intro V.
 rewrite (scan_relocated _ _ _ _ _ _ _ _ W B R);replace (p+n-p) with n by lia;now rewrite Nat.eqb_refl. Qed.
Print Assumptions relocated_program.

Definition proof_width r:=match commands r with Some ws=>length (flat_map PhysicalRelease.spell ws)|None=>0 end.
Lemma row_program m h s o a k p end_ lead r ws :
 row_at m h s o a k p end_ lead=Some r -> commands r=Some ws -> program m p end_=Some ws.
Proof. unfold row_at;intros H C;revert H;repeat match goal with
 | |-context[if ?test then _ else _]=>destruct test eqn:?
 | |-context[match table ?m ?base ?count ?i with _=>_ end]=>destruct (table m base count i)
 | |-context[match descriptors ?m ?p ?n with _=>_ end]=>destruct (descriptors m p n)
 | |-context[match descriptor ?n with _=>_ end]=>destruct (descriptor n)
 | |-context[match body ?m ?p with _=>_ end]=>destruct (body m p)
 | |-context[option_map _ (body ?m ?p)]=>destruct (body m p)
 | |-context[option_map _ (program ?m ?p ?e)]=>destruct (program m p e) eqn:?
 end;intro H;inversion H;subst;try discriminate;inversion C;subst;auto. Qed.
Definition widths rs:=fold_right (fun r n=>proof_width r+n) 0 rs.
Lemma rows_charge m h count s o a p rs : rows m h count s o a p=Some rs ->
 p+length rs+widths rs+5<=extent m.
Proof. revert s o a p rs;induction count as [|k IH];intros;cbn [rows] in H.
 - destruct (_ && _) eqn:T;inversion H;subst. apply andb_true_iff in T as [T _];apply Nat.leb_le in T;cbn;lia.
 - destruct (command m p (extent m-4)) as [[w j]|] eqn:C;try discriminate.
   set (q:=p+PhysicalRelease.little (snd w)) in *;destruct (_ && _) eqn:B;try discriminate.
   destruct (row_at _ _ _ _ _ _ _ _ _) as [r|] eqn:E;try discriminate.
   destruct (rows _ _ _ _ _ _ _) as [rest|] eqn:R;inversion H;subst.
   specialize (IH _ _ _ _ _ R);destruct (command_span _ _ _ _ _ C) as [_ [J _]].
   apply andb_true_iff in B as [L _];apply Nat.leb_le in L.
   cbn [length widths fold_right] in *;unfold proof_width at 1.
   fold (widths rest);destruct (commands r) as [ws|] eqn:T;[|lia].
   apply (row_program _ _ _ _ _ _ _ _ _ _ _ E) in T;destruct (exact_program _ _ _ _ T) as [f [_ [_ P]]];lia. Qed.
Theorem file_charge m rs : read m=Some rs -> length rs+widths rs+5<=extent m.
Proof. unfold read;destruct (directory m) as [h|];try discriminate.
 intro R;apply rows_charge in R;lia. Qed.
Print Assumptions file_charge.
