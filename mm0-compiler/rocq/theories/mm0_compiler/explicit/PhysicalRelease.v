From Stdlib Require Import List PeanoNat Lia.
From PTSrk.MM0Compiler.Explicit Require Wire GroundCallWire SymbolicWire ConversionWire.
Import ListNotations.
Import ConversionWire.

(** A physical table image can contain any number of overlapping views. An
    operation or assertion takes its kind from a separate statement packet. *)
Definition kind r := match r with sort_row _=>4 | op_row k _ _ _ | assertion k _ _ _=>k end.
Definition directory_row r :=
  marker (kind r)::match r with assertion _ _ _ (Some (xs,g))=>marker (length xs)::program xs g | _=>[] end.
Definition physical table (rs:list row) := @length nat table+length rs.
Definition pooled k table rs := map marker ([76;k;length table]++table)++flat_map directory_row rs.
Definition export k table rs := if SymbolicWire.total D rs <=? physical table rs
  then file k rs else pooled k table rs.

Section Sizes.
Variable w:nat->nat.
Hypotheses (width:forall i,w i<=16) (zero:w 0=1) (one:w 1=1).
Local Abbreviation weight := (bytes w).
Lemma markers_bound xs : weight (map marker xs)<=20*length xs.
Proof. exact (markers w width zero one (fun i:nat=>i) xs). Qed.
Lemma row_bound r : valid r -> weight (directory_row r)<=40+198*P r.
Proof.
  intro H. unfold directory_row; rewrite bytes_cons.
  pose proof (SymbolicWire.mark_size w width zero one (kind r)) as K.
  change (Wire.size w (write (marker (kind r)))<=20) in K.
  destruct r as [f|k ps z u|k ps u [[xs g]|]]; cbn [P valid] in *; try (change (weight []) with 0; lia).
  rewrite bytes_cons. pose proof (SymbolicWire.mark_size w width zero one (length xs)) as X.
  change (Wire.size w (write (marker (length xs)))<=20) in X.
  pose proof (proof_bytes w width zero one xs g H); unfold instruction in *; lia.
Qed.
Lemma pool_bytes k tab rs : Forall valid rs ->
  36+Wire.size w (payload (pooled k tab rs))<=112+40*physical tab rs+198*SymbolicWire.total P rs.
Proof.
  intro H. assert (B:weight (flat_map directory_row rs)<=40*length rs+198*SymbolicWire.total P rs).
  { induction H; [reflexivity|]. cbn [flat_map length SymbolicWire.total]; rewrite bytes_app.
    pose proof (row_bound _ H); lia. }
  assert (A:weight (pooled k tab rs)<=60+40*physical tab rs+198*SymbolicWire.total P rs).
  { unfold pooled,physical; rewrite bytes_app. pose proof (markers_bound ([76;k;length tab]++tab)).
    rewrite length_app in H0; cbn [length] in H0; lia. }
  unfold payload; cbn [Wire.size fold_right]; fold (weight (pooled k tab rs)).
  pose proof (width (length (pooled k tab rs))); lia.
Qed.
Theorem file_bytes k tab rs : Forall valid rs ->
  36+Wire.size w (payload (export k tab rs))<=112+100*physical tab rs+198*SymbolicWire.total P rs.
Proof. intro H; unfold export. destruct (Nat.leb_spec0 (SymbolicWire.total D rs) (physical tab rs)).
  - pose proof (physical_budget w width zero one k rs H); lia.
  - pose proof (pool_bytes k tab rs H); lia.
Qed.
End Sizes.

(** Operand-width bytes of an MMB command follow its one opcode byte.
    Each statement packet likewise starts with a byte; the rest of the
    header and declaration proof need no space charge in the export. *)
Definition word := (nat*list nat)%type.
Definition spell (s:word) := fst s::snd s.
Definition little := fold_right (fun b n:nat=>b+256*n) 0.
Definition decode (s:word) := fst s mod 64+64*little (snd s).
Definition proof_code r := match r with assertion _ _ _ (Some (xs,_))=>map fst xs | _=>[] end.
Record packet := Packet { decoded:row; first:nat; framing:list nat; commands:list word }.
Definition aligned p := proof_code (decoded p)=map decode (commands p).
Definition packet_bytes p := first p::framing p++flat_map spell (commands p).
Lemma instruction_count r : length (proof_code r)=P r.
Proof. destruct r as [f|k ps z u|k ps u [[xs g]|]]; cbn [P proof_code]; auto using length_map. Qed.
Lemma span_covers xs : length xs<=length (flat_map spell xs).
Proof. induction xs; [reflexivity|]. cbn [flat_map length]; rewrite length_app.
  change (S (length xs)<=S (length (snd a))+length (flat_map spell xs)); lia. Qed.
Theorem unique_source_charge tab ps : Forall aligned ps ->
  physical tab (map decoded ps)+SymbolicWire.total P (map decoded ps)<=
  length (tab++flat_map packet_bytes ps).
Proof. intro H; unfold physical; rewrite length_app.
  induction H; [cbn;lia|]. cbn [map flat_map SymbolicWire.total length]; rewrite length_app.
  unfold packet_bytes at 1; cbn [length]; rewrite length_app.
  unfold aligned in H; apply (f_equal (@length nat)) in H; rewrite length_map,instruction_count in H.
  pose proof (span_covers (commands x)); lia.
Qed.
Print Assumptions file_bytes.
Print Assumptions unique_source_charge.

(** Meter the primitive traversal executed at Unfold. k unary constructors
    precede one formal in the definition. The proposed expansion resides in
    the shared arena at k+j and its actual argument at j. *)
Fixpoint match_spine k target actual := match k,target with
  | 0,_=>(Nat.eqb target actual,1)
  | S l,S t=>let '(ok,v):=match_spine l t actual in (ok,S v)
  | _,_=>(false,1) end.
Lemma shifted_match k j : match_spine k (k+j) j=(true,S k).
Proof. induction k; cbn; [now rewrite Nat.eqb_refl|now rewrite IHk]. Qed.
Fixpoint shift_work k first count := match count with 0=>0 | S r=>
  snd (match_spine k (k+first) first)+shift_work k (S first) r end.
Theorem shifted_visits k first r : shift_work k first r=(k+1)*r.
Proof. revert first; induction r; intros; cbn [shift_work]; [lia|].
  rewrite shifted_match,IHr; cbn; lia. Qed.
(** In words the family uses k+1 shared prefix cells, 2k-1 new spine
    nodes and a fixed number of proof instructions per use. Even allowing
    arbitrary constants for that linear encoding and for M cannot cover all
    measured traversals. This is a lower bound for this replay algorithm. *)
Theorem no_linear_spine_scan (a b c:nat) :
  exists k, c*(a+b*k)<shift_work k 0 k.
Proof. exists (S (c*(a+b+1))); rewrite shifted_visits; nia. Qed.
Print Assumptions shifted_visits.
Print Assumptions no_linear_spine_scan.

(** A relocated MMB image copies the union of the referenced data spans
    in address order. Registering another overlapping range does not copy
    its bytes a second time. Header padding uses at most seven bytes and
    each selected row contributes at most one pointer and one alignment gap. *)
Definition selected_bytes {X} (used:nat->bool) (xs:list X) :=
  filter (fun p=>used (fst p)) (combine (seq 0 (length xs)) xs).
Lemma distinct_bytes {X} used (xs:list X) : length (selected_bytes used xs)<=length xs.
Proof. unfold selected_bytes;eapply Nat.le_trans;[apply filter_length_le|].
  rewrite length_combine,length_seq;lia. Qed.
Definition relocated_charge src used (rows:list packet) :=
  47+15*length rows+length (@selected_bytes nat used src).
Theorem relocated_source prefix ps suffix used :
  Forall aligned ps ->
  let src:=prefix++flat_map packet_bytes ps++suffix in
  relocated_charge src used ps+length ps+SymbolicWire.total P (map decoded ps)<=47+17*length src.
Proof.
  intros A src;pose proof (unique_source_charge [] ps A) as Q;unfold physical in Q;
    cbn [length List.app] in Q;rewrite length_map in Q.
  pose proof (distinct_bytes used src);unfold relocated_charge;unfold src in *;rewrite !length_app in *;lia.
Qed.
Theorem independent_pin roots ops table rows logical :
  roots<=length ops -> Forall (fun p=>code p=[] \/ SymbolicWire.forest 1 (code p)) ops ->
  SymbolicWire.total pin_units ops<=logical ->
  (if logical<=?physical table rows then 33+16*(2+roots+SymbolicWire.total pin_fields ops)
   else 28+16+physical table rows)<=65+96*physical table rows.
Proof. intros R H L;destruct (Nat.leb_spec0 logical (physical table rows));
  pose proof (interpretation_budget _ _ R H);lia. Qed.
Print Assumptions relocated_source.
Print Assumptions independent_pin.
