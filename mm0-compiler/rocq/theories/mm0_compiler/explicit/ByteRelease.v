From Stdlib Require Import List NArith PeanoNat Bool Lia.
From PTSrk.MM0Compiler.Binary Require Words NativeWire.
From PTSrk.MM0Compiler.Explicit Require Wire SymbolicWire ConversionWire StockPlan
  WordPlan StockRelease StockRecords PublicRead Release.
From PTSrk.ExplicitPTS Require CompactRefinement WordBounds CompactMachine.
Import ListNotations.
Local Open Scope list_scope.
Local Abbreviation octets := Words.bytes.
Local Abbreviation W := ConversionWire.entry.
Local Abbreviation num i := (NativeWire.put_nat (N.of_nat i)).
Definition fits i := NativeWire.fits_nat (N.of_nat i)=true.

Fixpoint bytes (fs:list Wire.field) (tail:octets) : octets := match fs with
| []=>tail | Wire.tag t::r=>N.of_nat t::bytes r tail
| Wire.number n::r=>num n (bytes r tail) end.
Definition entry e := bytes (ConversionWire.write e).
Definition entries es := fold_right entry ([]:octets) es.
Definition title : octets :=
  [69;120;112;108;105;99;105;116;32;80;84;83;114;107;32;80;114;111;
   111;102;32;67;101;114;116;105;102;105;99;97;116;101;32;118;55]%N.
Definition line (cr:bool) := if cr then [13;10]%N else [10]%N.
Definition file cr es := title++line cr++num (length es) (entries es).
Definition emit rs :=
  let back:=WordPlan.output (WordPlan.run WordPlan.start rs) in
  title++line false++num (length back) (fold_left (fun tail e=>entry e tail) back []).
Theorem writer rs H : emit rs=file false (StockPlan.stream (StockPlan.compile rs H)).
Proof. unfold emit,file,entries;rewrite <-(WordPlan.emitted rs H),length_rev,fold_left_rev_right;reflexivity. Qed.

Fixpoint drop (prefix xs:octets) : option octets := match prefix,xs with
| [],_=>Some xs | b::bs,c::cs=>if N.eqb b c then drop bs cs else None
| _,_=>None end.
Lemma drop_spec p xs r : drop p xs=Some r <-> xs=p++r.
Proof. revert xs;induction p as [|a p IH];intros xs.
  - cbn;split;congruence.
  - destruct xs as [|b xs];[split;discriminate|];cbn [drop List.app].
    destruct (N.eqb_spec a b);subst;[rewrite IH|];split;congruence.
Qed.
Definition get xs := option_map (fun '(n,rest)=>(N.to_nat n,rest)) (NativeWire.get_nat xs).
Lemma get_num i tail : fits i -> get (num i tail)=Some(i,tail).
Proof. intro F;unfold get;rewrite NativeWire.get_put_nat by exact F;cbn [option_map];now rewrite Nat2N.id. Qed.

Local Open Scope N_scope.
Definition right (make:nat->nat->W) xs := match xs with
| 4::5::ys=>match get ys with Some(a,5::zs)=>option_map (fun '(b,_)=>make a b) (get zs)
                              | _=>None end | _=>None end.
Definition guess (xs:octets) : option W := match xs with
| 0::ys=>match get ys with Some(n,8::_)=>Some (ConversionWire.marker n)
          | Some(_,0::_ )=>Some ConversionWire.fresh | _=>None end
| 5::ys=>match get ys with
  | Some(j,8::rest)=>right (ConversionWire.cite j) rest
  | Some(_,1::0::3::5::zs)=>match get zs with
       | Some(_,8::rest)=>right ConversionWire.port rest | _=>None end
  | _=>None end | _=>None end.
Local Close Scope N_scope.
Definition representable e := match e with
| ConversionWire.plain (SymbolicWire.mark n)=>fits n
| ConversionWire.plain SymbolicWire.fresh=>True
| ConversionWire.plain (SymbolicWire.port a b)=>fits a /\ fits b
| ConversionWire.cite j a b=>fits j /\ fits a /\ fits b end.
Lemma guessed e tail : representable e -> guess (entry e tail)=Some e.
Proof.
  destruct e as [[n| |a b]|j a b];cbn [representable].
  - intro H;change (guess (0::num n (8::0::0::tail))%N = Some (ConversionWire.marker n)). unfold guess;now rewrite get_num.
  - intros _;reflexivity.
  - intros [A B];change (guess (5::num a (1::0::3::5::num a (8::4::5::num a (5::num b tail))))%N = Some (ConversionWire.port a b)).
    unfold guess,right;repeat rewrite get_num by assumption;reflexivity.
  - intros [J [A B]];change (guess (5::num j (8::4::5::num a (5::num b tail)))%N = Some (ConversionWire.cite j a b)).
    unfold guess,right;repeat rewrite get_num by assumption;reflexivity.
Qed.

Lemma raw_append k n xs ys : NativeWire.raw k n (xs++ys)=NativeWire.raw k n xs++ys.
Proof. revert n xs;induction k;intros;[reflexivity|exact (IHk _ ((_ mod 256)%N::xs))]. Qed.
Lemma group_append k n flag xs ys :
  NativeWire.group k n flag (xs++ys)=NativeWire.group k n flag xs++ys.
Proof. unfold NativeWire.group;exact (raw_append _ _ (_::xs) ys). Qed.
Lemma field_append ks n xs ys : NativeWire.field ks n (xs++ys)=NativeWire.field ks n xs++ys.
Proof. revert n xs;induction ks as [|k ks IH];intros;[reflexivity|].
  destruct ks as [|a ks];[apply group_append|].
  set (suffix:=a::ks) in *.
  change (NativeWire.group k (n/NativeWire.capacity suffix)%N 128
    (NativeWire.field suffix (n mod NativeWire.capacity suffix)%N (xs++ys)) =
    NativeWire.group k (n/NativeWire.capacity suffix)%N 128
    (NativeWire.field suffix (n mod NativeWire.capacity suffix)%N xs)++ys).
  rewrite IH;apply group_append.
Qed.
Lemma num_tail n xs : num n xs=num n []++xs.
Proof. exact (field_append _ _ [] xs). Qed.
Lemma entry_append e tail : entry e tail=entry e []++tail.
Proof. unfold entry;induction (ConversionWire.write e) as [|[t|n] fs IH];cbn [bytes];[reflexivity|now rewrite IH|rewrite IH;apply field_append].
Qed.
Definition earlier i e := match e with
| ConversionWire.plain (SymbolicWire.port a b)=>(a <? i) && (b <? i)
| ConversionWire.cite j a b=>(j <? i) && (a <? i) && (b <? i)
| _=>true end.
Fixpoint scoped i es := match es with []=>True | e::r=>earlier i e=true /\ scoped (S i) r end.

(** Guessing examines only the discriminants. The second pass is bounded by
    one record and checks every tag, annotation, repeated reference and Nat. *)
Definition one i xs := match guess xs with None=>None | Some e=>
  if earlier i e then option_map (pair e) (drop (entry e []) xs) else None end.
Fixpoint many count i xs : option (list W) := match count with
| 0=>match xs with []=>Some []|_=>None end
| S n=>match one i xs with None=>None|Some(e,r)=>option_map (cons e) (many n (S i) r) end end.
Fixpoint consume n i xs acc := match n with
| 0=>match xs with []=>Some (rev_append acc [])|_=>None end
| S m=>match one i xs with None=>None|Some(e,r)=>consume m (S i) r (e::acc) end end.
Lemma consume_many n i xs acc : consume n i xs acc=option_map (rev_append acc) (many n i xs).
Proof. revert i xs acc;induction n;intros i xs acc;[destruct xs;reflexivity|].
 cbn [consume many];destruct (one i xs) as [[e r]|];[|reflexivity].
 rewrite IHn;destruct (many n (S i) r);reflexivity. Qed.
Definition read_many n xs := consume n 0 xs [].
Lemma read_many_exact n xs : read_many n xs=many n 0 xs.
Proof. unfold read_many;rewrite consume_many;destruct (many n 0 xs);reflexivity. Qed.
Definition body xs := match get xs with None=>None|Some(n,_) => match drop (num n []) xs with
  | Some r=>read_many n r |None=>None end end.
Definition read xs := match drop title xs with None=>None | Some tail=>
  match drop (line false) tail with Some r=>option_map (pair false) (body r)
  | None=>match drop (line true) tail with Some r=>option_map (pair true) (body r)
          | None=>None end end end.
Lemma one_exact i e tail : representable e -> earlier i e=true ->
  one i (entry e tail)=Some(e,tail).
Proof. intros H E;unfold one;rewrite guessed,E by assumption.
  rewrite (entry_append e tail);rewrite (proj2 (drop_spec _ _ _) eq_refl);reflexivity. Qed.
Lemma many_exact i es : Forall representable es -> scoped i es ->
  many (length es) i (entries es)=Some es.
Proof. intros R;revert i;induction R as [|x l Rx R IHForall];intros i Hs;[reflexivity|];destruct Hs as [E S'].
  cbn [length entries fold_right many];rewrite one_exact by assumption.
  change (option_map (cons x) (many (length l) (S i) (entries l))=Some (x::l)).
  now rewrite IHForall. Qed.
Theorem read_written cr es : fits (length es) -> Forall representable es -> scoped 0 es ->
  read (file cr es)=Some(cr,es).
Proof. intros F H S';unfold read,file;rewrite (proj2 (drop_spec _ _ _) eq_refl).
  destruct cr;cbn [line List.app drop N.eqb Pos.eqb];unfold body;rewrite get_num by assumption;
    rewrite (num_tail (length es) (entries es)),(proj2 (drop_spec _ _ _) eq_refl),read_many_exact,many_exact by assumption;reflexivity.
Qed.
Lemma many_sound n i xs es : many n i xs=Some es ->
  length es=n /\ xs=entries es /\ scoped i es.
Proof. revert i xs es;induction n;intros i xs es H.
  - destruct xs;cbn [many] in H;inversion H;subst;repeat split;easy.
  - cbn [many] in H;unfold one in H.
    destruct (guess xs) as [e|];[|discriminate];destruct (earlier i e) eqn:E;try discriminate.
    destruct (drop (entry e []) xs) as [r|] eqn:D;try discriminate.
    cbn [option_map] in H;destruct (many n (S i) r) as [out|] eqn:R;inversion H;subst.
    destruct (IHn _ _ _ R) as [L [D' S']];apply drop_spec in D.
    split;[cbn;congruence|];split;[rewrite D,D';symmetry;apply entry_append|exact (conj E S')].
Qed.
Lemma body_sound xs es : body xs=Some es -> xs=num (length es) (entries es) /\ scoped 0 es.
Proof. unfold body;destruct (get xs) as [[n t]|];try discriminate.
  destruct (drop (num n []) xs) as [r|] eqn:D;try discriminate;rewrite read_many_exact;intros H.
  destruct (many_sound _ _ _ _ H) as [<- [-> S']];apply drop_spec in D;subst;split;auto.
  symmetry;apply (field_append _ _ [] _).
Qed.
Theorem accepted_bytes xs cr es : read xs=Some(cr,es) -> xs=file cr es /\ scoped 0 es.
Proof. unfold read;destruct (drop title xs) as [r|] eqn:D;try discriminate.
  apply drop_spec in D;subst. destruct (drop (line false) r) as [t|] eqn:L.
  - destruct (body t) as [s|] eqn:B;intros H;inversion H;subst.
    destruct (body_sound _ _ B) as [-> E];apply drop_spec in L;subst;auto.
  - destruct (drop (line true) r) as [t|] eqn:C;try discriminate.
    destruct (body t) as [s|] eqn:B;intros H;inversion H;subst.
    destruct (body_sound _ _ B) as [-> E];apply drop_spec in C;subst;auto.
Qed.
Print Assumptions writer.
Print Assumptions read_written.
Print Assumptions accepted_bytes.

Lemma scope_snoc i es e : scoped i es -> earlier (i+length es) e=true -> scoped i (es++[e]).
Proof. revert i;induction es as [|a es IH];intros i H E.
  - cbn [length] in E;rewrite Nat.add_0_r in E;exact (conj E I).
  - destruct H as [A H];split;[exact A|];apply IH;auto.
    cbn [length] in E;now rewrite Nat.add_succ_r in E. Qed.
Lemma absolute_before g (i:Syntax.Fin g) : CompactRefinement.absolute i<g.
Proof. unfold CompactRefinement.absolute;pose proof (CompactRefinement.index_lt i);lia. Qed.
Lemma written_scope {g} F m es : @StockRelease.written g F m es -> length es=g /\ scoped 0 es.
Proof. induction 1;[split;constructor| | | |];destruct IHwritten as [L Sc];
    split;try (rewrite length_app;cbn;lia);apply scope_snoc;auto;cbn [length earlier ConversionWire.port ConversionWire.marker ConversionWire.fresh];
    rewrite Nat.add_0_l,L;repeat rewrite Bool.andb_true_iff;repeat split;apply Nat.ltb_lt,absolute_before.
Qed.
Definition public xs := match read xs with Some(_,es)=>PublicRead.read (flat_map PublicRead.lit es)|None=>None end.
Theorem recover k table rs H :
  let req:=Release.common k table rs in let es:=StockPlan.stream (StockPlan.compile req H) in
  fits (length es)->Forall representable es->Forall PublicRead.good rs->
  let pool:=negb (SymbolicWire.total ConversionWire.D (map Release.raw rs)<=?Release.D table rs) in
  public (emit req)=Some(k,(if pool then Some table else None),map (PublicRead.row_data pool) rs).
Proof. intros req es F Hf G;unfold public;rewrite (writer req H), read_written;auto.
  - apply PublicRead.recover,G.
  - apply (proj2 (written_scope _ _ _ (StockPlan.emitted _))).
Qed.

Lemma raw_size k n tail : length (NativeWire.raw k n tail)=k+length tail.
Proof. revert n tail;induction k;intros;cbn [NativeWire.raw];[reflexivity|rewrite IHk;cbn;lia]. Qed.
Definition group_size := fold_right (fun k a=>S k+a) 0.
Lemma field_size ks n tail : length (NativeWire.field ks n tail)=group_size ks+length tail.
Proof. revert n;induction ks as [|k ks IH];intros;[reflexivity|].
  destruct ks as [|j rest];[unfold NativeWire.field,NativeWire.group;rewrite raw_size;cbn;lia|].
  set (suffix:=j::rest) in *.
  change (length (NativeWire.group k (n/NativeWire.capacity suffix)%N 128
    (NativeWire.field suffix (n mod NativeWire.capacity suffix)%N tail)) =
    S k+group_size suffix+length tail).
  unfold NativeWire.group;rewrite raw_size;cbn [length];rewrite IH;lia.
Qed.
Definition width i := group_size (firstn (NativeWire.order (N.of_nat i)) NativeWire.groups).
Lemma widths i : width i<=16.
Proof. unfold width,NativeWire.order;repeat match goal with |- context[if ?b then _ else _]=>destruct b end;cbn;lia. Qed.
Lemma length_fields fs tail : length (bytes fs tail)=Wire.size width fs+length tail.
Proof. induction fs as [|[t|n] fs IH];cbn [bytes Wire.size fold_right length];auto.
  - lia.
  - unfold NativeWire.put_nat;rewrite field_size,IH;unfold width;lia.
Qed.
Lemma length_entries es : length (entries es)=ConversionWire.bytes width es.
Proof. induction es;[reflexivity|]. change (length (entry a (entries es))=ConversionWire.bytes width (a::es)).
  unfold entry;rewrite length_fields,IHes,ConversionWire.bytes_cons;reflexivity.
Qed.
Theorem serialized_size es : length (file false es)=36+Wire.size width (ConversionWire.payload es).
Proof. unfold file;rewrite !length_app;unfold NativeWire.put_nat;rewrite field_size,length_entries.
  reflexivity. Qed.
Theorem stock_from_bytes rs H :
  let b:=StockPlan.compile rs H in let es:=StockPlan.stream b in
  fits (length es) -> Forall representable es ->
  read (emit rs)=Some (false,es) /\
  let checked:=WordBounds.run_records (StockRecords.records (StockPlan.lib b)) in
  CompactMachine.out checked=true /\ CompactMachine.visits checked<=20*(2+9*length es) /\
  WordBounds.live_words checked<=24*(2+9*length es).
Proof. intros b es F Hp;pose proof (StockPlan.emitted b) as W;split.
  - rewrite (writer rs H);apply read_written;auto;apply (proj2 (written_scope _ _ _ W)).
  - apply (StockRelease.stock_bounds _ _ _ _ W), (StockRecords.complete _ _ _ W).
Qed.
Print Assumptions recover.
Print Assumptions serialized_size.
Print Assumptions stock_from_bytes.
