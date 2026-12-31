From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetAdd NetControl NetPropagate NetBatch.
From PTSrk.ExplicitPTS Require PRAMProgram.
Import ListNotations.

Lemma inc_trace bs : exists d v,trace (Job (Local Increment) (stream bs) []) d v
  [stream (increment bs)] /\ d<=2*(length bs+1) /\ v<=2*(length bs+1).
Proof.
  induction bs as [|[|] tl IH];try solve [exists 1,1;split;[eapply job;[reflexivity|constructor]|cbn;lia]].
  destruct IH as [d [v [T [D V]]]]; eexists;eexists;split.
  - eapply job;[reflexivity|];eapply wait_trace;[exact T|reflexivity|constructor].
  - cbn [length];lia.
Qed.
Lemma add_trace xs : forall ys q,exists d v,trace (Job (Local (Plus q)) (stream xs) [stream ys]) d v
  [stream (plus xs ys q)] /\ d<=3*(length xs+length ys+1) /\ v<=3*(length xs+length ys+1).
Proof.
  induction xs as [|x xs IH];intros ys q.
  - destruct q;[|exists 1,1;split;[eapply job;[reflexivity|constructor]|lia]].
    destruct (inc_trace ys) as [d [v [T [D V]]]];eexists;eexists;split;[eapply job;[reflexivity|exact T]|cbn [length];lia].
  - destruct ys as [|y ys].
    + destruct x,q;try solve [exists 2,2;split;[do 2(eapply job;[reflexivity|]);constructor|cbn;lia]].
      destruct (inc_trace xs) as [d [v [T [D V]]]];eexists;eexists;split.
      * do 2(eapply job;[reflexivity|]);eapply wait_trace;[exact T|reflexivity|constructor].
      * cbn [length];lia.
    + destruct (IH ys ((q&&x)||(y&&(q||x)))) as [d [v [T [D V]]]].
      eexists;eexists;split.
      * destruct q,x,y. all:do 2(eapply job;[reflexivity|]);eapply wait_trace;[exact T|reflexivity|constructor].
      * cbn [length];lia.
Qed.
Fixpoint product (ys xs acc : list bool) :=
  match ys with [] => acc | b::tl => product tl (false::xs) (if b then plus xs acc false else acc) end.
Lemma product_value ys : forall xs acc, number (product ys xs acc)=number acc+number xs*number ys.
Proof. induction ys as [|b ys IH];intros;cbn [product number];[lia|];rewrite IH;destruct b;rewrite ?plus_value;cbn;nia. Qed.
Lemma product_trace ys : forall xs acc lim,length xs+length ys<=lim->length acc+length ys<=lim->
  exists d v, trace (Job Multiply (stream ys) [stream xs;stream acc]) d v [stream (product ys xs acc)] /\
   d<=(length ys+1)*(12*lim+20) /\ v<=(length ys+1)*(12*lim+20) /\ length(product ys xs acc)<=lim.
Proof.
  induction ys as [|b ys IH];intros xs acc lim LX LA;destruct (stream_size xs) as [C A].
  - destruct (keep_after_erase _ (stream acc) C) as [d [v [T [D V]]]];eexists;eexists;split;[eapply job;[reflexivity|exact T]|cbn [length product] in *;lia].
  - cbn [length] in LX,LA;destruct b.
    + destruct (joined_copy _ C) as [dc [vc [Cp [Dc Vc]]]], (add_trace xs acc false) as [da [va [Add [Da Va]]]].
      pose proof (height_size _ C);pose proof (plus_length xs acc false).
      destruct (IH (false::xs) (plus xs acc false) lim ltac:(cbn [length];lia) ltac:(lia))
        as [d [v [T [D [V L]]]]]. eexists;eexists;split.
      * eapply job;[reflexivity|];eapply wait_trace;[exact Cp|reflexivity|];
        eapply wait_trace;[exact Add|reflexivity|exact T].
      * cbn [length product];split;[nia|split;[nia|exact L]].
    + destruct (IH (false::xs) acc lim ltac:(cbn [length];lia) ltac:(lia))
        as [d [v [T [D [V L]]]]]. eexists;eexists;split;[eapply job;[reflexivity|exact T]|].
      cbn [length product];split;[nia|split;[nia|exact L]].
Qed.

Fixpoint columns xs ys : list (bool*bool) :=
  match xs with [] => map (fun y=>(false,y)) ys
  | x::tl => match ys with [] => (x,false)::columns tl [] | y::us=>(x,y)::columns tl us end end.
Fixpoint flag md ps q := match ps with []=>q | (a,b)::tl=>flag md tl (next_flag md a b q) end.
Fixpoint difference_bits md ps q :=
  match ps with []=>[] | (a,b)::tl=>let tail:=difference_bits md tl (next_flag md a b q) in
  match md with Equal|Less=>tail | _=>xorb (xorb a b) q::tail end end.
Lemma columns_length xs : forall ys,length(columns xs ys)=Nat.max (length xs) (length ys).
Proof. induction xs as [|x xs IH];intros ys;[cbn [columns length Nat.max];apply length_map|].
  destruct ys;cbn [columns length Nat.max];rewrite IH;cbn [length];lia. Qed.
Lemma columns_values xs : forall ys,number(map fst (columns xs ys))=number xs /\
  number(map snd (columns xs ys))=number ys.
Proof.
  induction xs as [|x xs IH];intros ys.
  - induction ys;cbn [columns map fst snd number Nat.b2n] in *;intuition lia.
  - destruct ys as [|y ys];[destruct (IH [])|destruct (IH ys)];cbn in *;split;lia.
Qed.
Lemma bit_lengths md ps : forall q,length(difference_bits md ps q)<=length ps.
Proof. induction ps as [|[a b] ps IH];intros;cbn;auto;specialize (IH (next_flag md a b q));destruct md;cbn in *;lia. Qed.
Lemma reversed_trace bs : forall acc,trace (Job ReverseBits (stream bs) [stream acc])
  (S(length bs)) (S(length bs)) [stream(rev bs++acc)].
Proof.
  induction bs as [|b bs IH];intros acc. all:eapply job;[reflexivity|].
  - constructor.
  - cbn [rev];rewrite <-app_assoc;exact (IH (b::acc)).
Qed.
Definition flag_bits (b:bool) := if b then [true] else [].
Lemma flag_value b : number(flag_bits b)=Nat.b2n b.
Proof. destruct b;reflexivity. Qed.
Definition results md (q:bool) bs :=
  match md with Difference=>[stream (if q then [] else bs)] | Less|Equal=>[boolean q]
  | Decrement=>[boolean q;stream bs] end.
Lemma finish_trace md q bs : exists d v,trace (finish_bits md q (stream (rev bs))) d v (results md q bs) /\
  d<=3*length bs+5 /\ v<=3*length bs+5.
Proof.
  destruct (stream_size (rev bs)) as [C A];rewrite length_rev in A.
  pose proof (reversed_trace (rev bs) []) as R;rewrite app_nil_r,rev_involutive,length_rev in R.
  destruct md,q;cbn [finish_bits results].
  all:try solve [match goal with |- context [Wait (Keep ?o) _] =>
    destruct (keep_after_erase _ o C) as [d [v [T [D V]]]] end;
    eexists;eexists;split;[exact T|lia]].
  all:try solve [eexists;eexists;split;[exact R|lia]].
  all:eexists;eexists;split;[eapply wait_trace;[exact R|reflexivity|constructor]|lia].
Qed.
Definition processed md ps q acc := finish_bits md (flag md ps q) (stream (rev(difference_bits md ps q)++acc)).
Lemma tail_trace md ys : forall q acc d v outs,
  trace (processed md (columns [] ys) q acc) d v outs ->
  trace (Job (TailBits md q) (stream ys) [stream acc]) (S(length ys)+d) (S(length ys)+v) outs.
Proof.
  induction ys as [|y ys IH];intros q acc d v outs T.
  - eapply job;[reflexivity|exact T].
  - eapply job;[reflexivity|]. unfold processed in T;cbn [columns map flag difference_bits] in T.
    destruct md;cbn [rev] in T.
    all:try rewrite <-app_assoc in T.
    all:first [apply (IH _ (xorb (xorb false y) q::acc) _ _ _ T)|apply (IH _ acc _ _ _ T)].
Qed.
Fixpoint consume (xs ys:list bool) :=
  match xs with []=>S(S(length ys))|_::rest=>S(S(consume rest (tl ys))) end.
Lemma consume_bound xs:forall ys,consume xs ys<=2*(length xs+length ys+1).
Proof. induction xs;intros [|y ys];cbn [consume length tl];try lia;
  first [pose proof (IHxs []);cbn [length] in *;lia|pose proof (IHxs ys);lia]. Qed.
Lemma low_trace md xs : forall ys q acc d v outs,
  trace (processed md (columns xs ys) q acc) d v outs ->
  trace (Job (LowBits md q) (stream xs) [stream ys;stream acc])
   (consume xs ys+d) (consume xs ys+v) outs.
Proof.
  induction xs as [|x xs IH];intros ys q acc d v outs T.
  - eapply job;[reflexivity|apply tail_trace;exact T].
  - destruct ys as [|y ys].
    all:do 2(eapply job;[reflexivity|]); unfold processed in T;cbn [columns flag difference_bits] in T;
      destruct md;cbn [rev] in T;try rewrite <-app_assoc in T.
    all:first [apply (IH [] _ (xorb (xorb x false) q::acc) _ _ _ T)|apply (IH [] _ acc _ _ _ T)|
               apply (IH ys _ (xorb (xorb x y) q::acc) _ _ _ T)|apply (IH ys _ acc _ _ _ T)].
Qed.
Lemma arithmetic_trace md xs ys q : let ps:=columns xs ys in exists d v,
  trace (Job (LowBits md q) (stream xs) [stream ys;Nil]) d v
    (results md (flag md ps q) (difference_bits md ps q)) /\
  d<=6*(length xs+length ys+2) /\ v<=6*(length xs+length ys+2).
Proof.
  intros ps. destruct (finish_trace md (flag md ps q) (difference_bits md ps q)) as [d [v [T [D V]]]].
  pose proof (bit_lengths md ps q) as B;unfold ps in B at 2;rewrite columns_length in B.
  eexists;eexists;split.
  - change Nil with (stream []). apply low_trace. unfold processed;rewrite app_nil_r;exact T.
  - pose proof (consume_bound xs ys);lia.
Qed.

Lemma word_range bs : number bs < 2^length bs.
Proof. induction bs as [|[|] tl IH]; cbn;lia. Qed.
Lemma minus_columns md ps : md=Difference \/ md=Decrement -> forall q,
  length(difference_bits md ps q)=length ps /\
  number(difference_bits md ps q)+number(map snd ps)+Nat.b2n q =
  number(map fst ps) + 2^length ps * Nat.b2n(flag md ps q).
Proof.
  intros Md;induction ps as [|[a b] ps IH];intros q.
  - destruct q;cbn;auto.
  - specialize (IH (borrow a b q));destruct Md as [M|M];subst md;destruct a,b,q;
      cbn [map fst snd difference_bits next_flag borrow length number Nat.b2n xorb andb orb flag] in *;
      rewrite Nat.pow_succ_r';split;nia.
Qed.
Lemma less_borrow ps : forall q, flag Less ps q=flag Difference ps q.
Proof. induction ps as [|[a b] ps IH];cbn;auto. Qed.
Lemma eq_columns ps : forall q,flag Equal ps q=
  (q && (number(map fst ps)=?number(map snd ps))).
Proof.
  induction ps as [|[a b] ps IH];intros q;[destruct q;reflexivity|].
  cbn [flag]; rewrite IH. destruct q,a,b;cbn [next_flag andb Bool.eqb map fst snd number Nat.b2n];
    repeat match goal with |- context [Nat.eqb ?u ?v] => destruct (Nat.eqb_spec u v) end;try reflexivity;lia.
Qed.
Lemma minus_exact md xs ys q : md=Difference \/ md=Decrement ->
  let ps:=columns xs ys in let b:=flag md ps q in let zs:=difference_bits md ps q in
    b=(number xs <? number ys+Nat.b2n q) /\
    (if b then 0 else number zs)=number xs-(number ys+Nat.b2n q) /\ length zs=Nat.max(length xs)(length ys).
Proof.
  intros Md ps b zs. destruct (minus_columns md ps Md q) as [L E].
  pose proof (word_range zs) as Range. destruct (columns_values xs ys) as [X Y].
  fold ps in X,Y; fold b zs in E,L. rewrite L in Range. rewrite X,Y in E.
  assert (LL:length ps=Nat.max (length xs) (length ys)) by apply columns_length.
  destruct b, (Nat.ltb_spec0 (number xs) (number ys+Nat.b2n q));cbn [Nat.b2n] in *;repeat split;lia.
Qed.

Lemma bit_zero xs : Nat.testbit (number xs) 0=hd false xs.
Proof.
  destruct xs as [|[|] tl];[reflexivity| |].
  - cbn [hd number Nat.b2n];rewrite Nat.add_comm;apply Nat.testbit_odd_0.
  - cbn [hd number Nat.b2n Nat.add];apply Nat.testbit_even_0.
Qed.
Lemma bit_succ b xs n : Nat.testbit (number (b::xs)) (S n)=Nat.testbit (number xs) n.
Proof. destruct b;cbn [number Nat.b2n];[rewrite Nat.add_comm;apply Nat.testbit_odd_succ;lia|apply Nat.testbit_even_succ;lia]. Qed.
Lemma test_index xs : forall idx lim,length xs<=lim->length idx<=lim->exists d v,
  trace (Job TestIndex (stream xs) [stream idx]) d v [boolean (Nat.testbit(number xs)(number idx))] /\
  d<=(length xs+1)*(14*lim+40) /\ v<=(length xs+1)*(14*lim+40).
Proof.
  induction xs as [|b xs IH];intros idx lim X I.
  - destruct (stream_size idx) as [C A];destruct (keep_after_erase _ Nil C) as [d [v [T [D V]]]].
    eexists;eexists;split;[cbn [number];rewrite Nat.bits_0;eapply job;[reflexivity|exact T]|cbn [length];lia].
  - set (ps:=columns idx []);set (q:=flag Decrement ps true);set (z:=difference_bits Decrement ps true).
    destruct (arithmetic_trace Decrement idx [] true) as [da [va [T [D V]]]].
    change (trace (Job (LowBits Decrement true) (stream idx) [Nil;Nil]) da va [boolean q;stream z]) in T.
    destruct (minus_exact Decrement idx [] true ltac:(auto)) as [B [N L]];fold ps q z in B,N,L.
    cbn [number length Nat.b2n] in B,N,L;rewrite Nat.max_0_r in L.
    destruct q.
    + destruct (stream_size xs) as [Cx Ax],(stream_size z) as [Cz Az].
      assert (Ok:copyable (Cell Nil (Cell (stream xs) (stream z)))) by (repeat constructor;assumption).
      destruct (keep_after_erase _ (boolean b) Ok) as [d [v [Et [De Ve]]]].
      symmetry in B;apply Nat.ltb_lt in B;replace (number idx) with 0 in * by lia.
      rewrite bit_zero; eexists;eexists;split.
      * eapply job;[reflexivity|]. eapply wait_trace;[exact T|reflexivity|]. eapply job;[reflexivity|exact Et].
      * cbn [agents] in De,Ve;cbn [length] in *;nia.
    + symmetry in B;apply Nat.ltb_ge in B.
      destruct (IH z lim ltac:(cbn [length] in X;lia) ltac:(lia)) as [d [v [Et [De Ve]]]].
      replace (number idx) with (S(number z)) by lia;rewrite bit_succ.
      eexists;eexists;split.
      * eapply job;[reflexivity|]. eapply wait_trace;[exact T|reflexivity|]. eapply job;[reflexivity|exact Et].
      * cbn [length] in *;nia.
Qed.

Lemma mask_trace cond l r : exists d v,trace (Job ChooseWord (stream cond) [stream l;stream r]) d v
  [stream(if number cond=?0 then r else l)] /\
  d<=4*(length cond+length l+length r+2) /\ v<=4*(length cond+length l+length r+2).
Proof.
  induction cond as [|[|] tl IH].
  - destruct (stream_size l) as [C A];destruct (keep_after_erase _ (stream r) C) as [d [v [T [D V]]]].
    eexists;eexists;split;[eapply job;[reflexivity|exact T]|cbn [length];lia].
  - destruct (stream_size tl) as [C A],(stream_size r) as [Cr Ar].
    assert (Ok:copyable(Cell(stream tl)(stream r))) by (now constructor).
    destruct (keep_after_erase _ (stream l) Ok) as [d [v [T [D V]]]].
    eexists;eexists;split;[eapply job;[reflexivity|exact T]|cbn [length agents] in *;lia].
  - destruct IH as [d [v [T [D V]]]]. eexists;eexists;split.
    + eapply job;[reflexivity|].
      replace (number(false::tl)=?0) with (number tl=?0);[exact T|].
      cbn [number Nat.b2n];destruct (Nat.eqb_spec (number tl) 0), (Nat.eqb_spec (0+2*number tl) 0);try reflexivity;lia.
    + cbn [length];lia.
Qed.
Lemma half_value xs : number (tl xs)=number xs/2.
Proof.
  destruct xs as [|[|] xs];[reflexivity| |];cbn [number Nat.b2n tl];rewrite (Nat.mul_comm 2 (number xs)),
    Nat.div_add by lia;cbn;lia.
Qed.
Lemma stream_flag b : stream (flag_bits b)=boolean b.
Proof. destruct b;reflexivity. Qed.
Definition arithmetic_bound lim:=(lim+1)*(30*lim+60).
Lemma raw_calculation op xs ys limit : length xs<=limit->length ys<=limit->
  exists out d v,trace (calculation op (stream xs) (stream ys)) d v [stream out] /\
    number out=PRAMProgram.calculate op (number xs) (number ys) /\
    length out<=2*limit+1 /\ d<=arithmetic_bound limit /\ v<=arithmetic_bound limit.
Proof.
  intros X Y;unfold arithmetic_bound;destruct op.
  - destruct (add_trace xs ys false) as [d [v [T [D V]]]];exists (plus xs ys false),d,v.
    split;[exact T|];rewrite plus_value;pose proof (plus_length xs ys false);cbn [PRAMProgram.calculate Nat.b2n];nia.
  - set (ps:=columns xs ys);set (q:=flag Difference ps false);set (out:=difference_bits Difference ps false).
    destruct (arithmetic_trace Difference xs ys false) as [d [v [T [D V]]]].
    fold ps q out in T. destruct (minus_exact Difference xs ys false ltac:(auto)) as [B [N L]];fold ps q out in N,L.
    exists (if q then [] else out),d,v;split;[exact T|]. destruct q;cbn in N |- *;repeat split;try lia;nia.
  - destruct (product_trace ys xs [] (2*limit) ltac:(lia) ltac:(cbn;lia)) as [d [v [T [D [V L]]]]].
    exists (product ys xs []),d,v;split;[exact T|]. rewrite product_value;cbn [PRAMProgram.calculate number];nia.
  - destruct (arithmetic_trace Less xs ys false) as [d [v [T [D V]]]].
    set (q:=flag Less (columns xs ys) false).
    destruct (minus_exact Difference xs ys false ltac:(auto)) as [B _];cbn [Nat.b2n] in B;rewrite Nat.add_0_r in B.
    assert (Q:q=(number xs<?number ys)) by (unfold q;now rewrite less_borrow,B).
    exists (flag_bits q),d,v;split;[rewrite stream_flag;exact T|].
    rewrite flag_value,Q;cbn [PRAMProgram.calculate];destruct (_<?_);cbn [flag_bits length];nia.
  - destruct (arithmetic_trace Equal xs ys true) as [d [v [T [D V]]]].
    set (q:=flag Equal (columns xs ys) true);destruct (columns_values xs ys) as [L R].
    assert (Q:q=(number xs=?number ys)) by (unfold q;rewrite eq_columns,L,R;reflexivity).
    exists (flag_bits q),d,v;split;[rewrite stream_flag;exact T|].
    rewrite flag_value,Q;cbn [PRAMProgram.calculate];destruct (_=?_);cbn [flag_bits length];nia.
  - destruct (test_index xs ys limit X Y) as [d [v [T [D V]]]].
    exists (flag_bits(Nat.testbit (number xs)(number ys))),d,v;split.
    + destruct (Nat.testbit (number xs)(number ys));exact T.
    + rewrite flag_value;cbn [PRAMProgram.calculate];destruct (Nat.testbit _ _);cbn [flag_bits length];nia.
Qed.

Fixpoint drop_zeros (xs:list bool) := match xs with false::tl=>drop_zeros tl | _=>xs end.
Definition canonical xs := rev(drop_zeros(rev xs)).
Lemma drop_zeros_trace xs : exists d v,trace (Job DropZeros (stream xs) []) d v
  [stream(rev(drop_zeros xs))] /\ d<=2*length xs+2 /\ v<=2*length xs+2.
Proof.
  induction xs as [|[|] tl IH].
  - exists 1,1;split;[eapply job;[reflexivity|constructor]|cbn;lia].
  - pose proof (reversed_trace (true::tl) []) as R;rewrite app_nil_r in R.
    eexists;eexists;split;[eapply job;[reflexivity|exact R]|cbn [length];lia].
  - destruct IH as [d [v [T [D V]]]];eexists;eexists;split;[eapply job;[reflexivity|exact T]|cbn [length];lia].
Qed.
Lemma number_app xs ys : number(xs++ys)=number xs+2^length xs*number ys.
Proof. induction xs;cbn;lia. Qed.
Lemma canonical_value xs : number(canonical xs)=number xs.
Proof.
  unfold canonical;rewrite <- (rev_involutive xs) at 2;generalize (rev xs);intros bs.
  induction bs as [|[|] bs IH];try reflexivity;cbn [rev drop_zeros];rewrite number_app;cbn [number Nat.b2n];lia.
Qed.
Lemma canonical_width xs w : number(canonical xs)<2^w -> length(canonical xs)<=w.
Proof.
  unfold canonical;generalize (rev xs);intros bs;induction bs as [|[|] bs IH];[cbn;lia| |exact IH].
  cbn [drop_zeros].
  cbn [rev];rewrite number_app,length_app,!length_rev;cbn [number length Nat.b2n];intros V.
  destruct (Nat.le_gt_cases (length bs+1) w);auto.
  assert (2^w<=2^length bs) by (apply Nat.pow_le_mono_r;lia). lia.
Qed.
Theorem instruction_trace op xs ys limit : length xs<=limit->length ys<=limit->
  exists raw d v,trace (Job (Compute op) (Cell (stream xs) (stream ys)) []) d v [stream(canonical raw)] /\
    number(canonical raw)=PRAMProgram.calculate op (number xs) (number ys) /\
    (forall w,PRAMProgram.calculate op (number xs) (number ys)<2^w -> length(canonical raw)<=w) /\
    d<=arithmetic_bound limit+6*limit+10 /\ v<=arithmetic_bound limit+6*limit+10.
Proof.
  intros X Y;destruct (raw_calculation op xs ys limit X Y) as [raw [d [v [T [Eq [L [D V]]]]]]].
  pose proof (reversed_trace raw []) as R;rewrite app_nil_r in R.
  destruct (drop_zeros_trace (rev raw)) as [ds [vs [S0 [Ds Vs]]]];rewrite length_rev in Ds,Vs.
  exists raw; eexists;eexists;split.
  - eapply job;[reflexivity|];eapply wait_trace;[exact T|reflexivity|];
    eapply wait_trace;[exact R|reflexivity|exact S0].
  - rewrite canonical_value,Eq;split;[reflexivity|]. split;[intros;apply canonical_width;now rewrite canonical_value,Eq|lia].
Qed.
