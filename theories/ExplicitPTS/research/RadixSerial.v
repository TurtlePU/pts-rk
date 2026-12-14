From Stdlib Require Import Arith.PeanoNat Lists.List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetBitVerdict NetUniform
  Serial RAMScope RecordCodec TheoremFile CompactRecords CompactRefinement Judgment Paths.
From PTSrk.ExplicitPTS.research Require Import RadixCatalog RadixFile RadixCatalogCost
  RadixFixedLevel RadixAddressed.
Import ListNotations.
Set Implicit Arguments.

(** Run the existing one-head reader to its proven time limit. Its ordinary
    rules consume the stream and construct its bank. The fuel bounds this
    functional interpreter; it is not supplied to the interaction net. *)
Definition step_reader c s := match NetBits.fire c s with Some u=>u |None=>s end.
Definition front c input :=
  Nat.iter ((100+4*c)*(length input+2)) (step_reader c) (boundary_state c 0 input []).

Lemma run_iter c d x y : NetBits.run c d x y -> Nat.iter d (step_reader c) x=y.
Proof.
  induction 1;[reflexivity|]. rewrite Nat.iter_succ_r.
  unfold step_reader at 2;rewrite H;exact IHrun.
Qed.
Lemma halted_iter c k y : NetBits.fire c y=None -> Nat.iter k (step_reader c) y=y.
Proof.
  intro F;induction k;[reflexivity|]. rewrite Nat.iter_succ_r.
  unfold step_reader at 2;now rewrite F.
Qed.

Lemma front_done c input d y :
  NetBits.run c d (boundary_state c 0 input []) y ->
  d <= (100+4*c)*(length input+2) -> NetBits.fire c y=None ->
  front c input=y.
Proof.
  intros Run Work Stop;unfold front.
  replace ((100+4*c)*(length input+2)) with (((100+4*c)*(length input+2)-d)+d) by lia.
  rewrite Nat.iter_add, (@run_iter _ _ _ _ Run);now apply halted_iter.
Qed.

Fixpoint field (t:NetWords.tree) : list bool :=
  match t with Bit b r=>b::field r | _=>[] end.
Definition cell t := match t with Blank=>[] | _ => [number (field t)] end.
Lemma field_stream bs : field (NetBits.stream bs) = bs.
Proof. induction bs;cbn;congruence. Qed.
Lemma cell_stream bs : cell (NetBits.stream bs) = [number bs].
Proof. destruct bs;cbn;[reflexivity|]. rewrite field_stream;reflexivity. Qed.
Lemma bank_read ws k :
  flat_map cell (map NetBits.stream ws++repeat Blank k) = map number ws.
Proof.
  rewrite flat_map_app. assert (B:flat_map cell (repeat Blank k)=[]) by (induction k;cbn;auto).
  rewrite B,app_nil_r;induction ws;[reflexivity|]. cbn [map flat_map];rewrite cell_stream,IHws;reflexivity.
Qed.

Definition check_bank (mode:bool) ws :=
  if mode then RecordCodec.aligned ws && RAMScope.accepts (records ws) else RadixFile.check_words ws.

(** The reader determines the length of the decoded bank. The compact
    checker uses that length and the encoding multiplier to choose a
    single padded width for every sort of half-block names. *)
Definition fixed_catalog field ts :=
  finish_catalog ts (fixed_gathered_levels field (catalog_bank ts) 0
    (padded_atlas ts) (RadixCatalog.exponent ts)).
Definition check_fixed_bank (mode:bool) c ws :=
  if mode then check_bank true ws else
  let field:=field_bits c (length ws) in
  from_words (RadixAddressed.evaluate (fixed_catalog field)) ws.
Lemma check_fixed_bank_agrees mode c ws : check_fixed_bank mode c ws=check_bank mode ws.
Proof.
  destruct mode;[reflexivity|]. unfold check_fixed_bank,check_bank,check_words,from_words.
  destruct (Framing.framed Framing.library (records ws));[|reflexivity].
  destruct (CompactRecords.parse (records ws)) as [f|];[|reflexivity].
  rewrite RadixAddressed.evaluate_agrees by
    (unfold fixed_catalog,prepare;now rewrite fixed_gathered_levels_exact).
  unfold check_file,RadixFile.evaluate,fixed_catalog,prepare;now rewrite fixed_gathered_levels_exact.
Qed.
Definition accepts_words (mode:bool) ws := RecordCodec.aligned ws=true /\
  if mode then exists n (G:Judgment.context n) e T, RAMScope.represents (records ws) (sequent G e T) /\ Judgment.judgment G e T
  else exists n (F:TheoremFile.file n),CompactRecords.represents (records ws) (encode_file F) /\ checked_file F.
Lemma check_bank_exact m ws : check_bank m ws=true <-> accepts_words m ws.
Proof. destruct m;[unfold check_bank,accepts_words;rewrite andb_true_iff,raw_tree_checker;reflexivity|apply compact_words_exact]. Qed.

Definition decide mode c input :=
  match front c input with
  | Pack (Answer t)=>check_fixed_bank mode c (flat_map cell (NetWords.words t))
  | _=>false end.

Theorem complete_word_stream m c ws : 0<c ->
  Forall (fun w:list bool=>length w=width c (length ws)) ws ->
  decide m c (concat ws)=check_bank m (map number ws).
Proof.
  intros C W;destruct (@serial_bit_bank c ws C W) as [d [t [Run [_ [Data Bound]]]]].
  unfold decide;rewrite (@front_done c (concat ws) d (Pack(Answer t)) Run) by (try reflexivity;nia).
  now rewrite Data,bank_read,check_fixed_bank_agrees.
Qed.

Theorem serial_decision m c input : 2<=c ->
  (decide m c input = true <->
   exists ws, concat ws=input /\ Forall (fun w:list bool=>length w=width c (length ws)) ws /\
     accepts_words m (map number ws)).
Proof.
  intro C;split.
  - intro Yes;destruct (bracket c (length input) ltac:(lia)) as [q [L U]].
    destruct (Nat.eq_dec (length input) (bits c q)) as [E|Bad].
    + set (ws:=chunks q (width c q) input).
      destruct (@chunk_spec q (width c q) input E) as [In [Count Width]];fold ws in In,Count,Width.
      assert (W:Forall (fun w:list bool=>length w=width c (length ws)) ws) by now rewrite Count.
      exists ws;split;[exact In|split;[exact W|]].
      rewrite <-check_bank_exact,<-(@complete_word_stream m c ws ltac:(lia) W),In; exact Yes.
    + assert (BadLength:forall j,length input<>bits c j).
      { intros j;destruct (Nat.le_gt_cases j q).
        - pose proof (NetBitVerdict.monotone_bits c j q H);lia.
        - pose proof (NetBitVerdict.monotone_bits c (S q) j H);lia. }
      destruct (serial_bit_reject c input ltac:(lia) BadLength) as [d [Run Bound]].
      unfold decide in Yes;rewrite (@front_done c input d Rejected Run) in Yes by (try reflexivity;nia);discriminate.
  - intros [ws [<- [W A]]];rewrite (@complete_word_stream m c ws ltac:(lia) W),check_bank_exact;exact A.
Qed.
Print Assumptions complete_word_stream.
Print Assumptions serial_decision.
