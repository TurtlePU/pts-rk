From Stdlib Require Import List PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax Context Typing Ranks.
From PTSrk.ExplicitPTS Require Import Judgment TheoremFile.
From PTSrk.ExplicitPTS Require CompactRecords CompactRefinement FileCosts WordBounds CompactMachine.
From PTSrk.MM0Compiler.Explicit Require Symbolic Sharing ConversionWire PhysicalRelease Wire SymbolicWire GroundCallWire.
Import ListNotations.
Local Abbreviation W := ConversionWire.entry.
Local Abbreviation abs := CompactRefinement.absolute.
Local Abbreviation arrow i j := (Sharing.arr (var i) (var j)).
Local Abbreviation lifted m := (fin_match None m).

(** Absolute entry numbers are used on the wire. Internally Fin g can
    address only entries strictly earlier than the current one. *)
Inductive written : forall {g}, file g->(Fin g->option nat)->list W->Prop :=
| empty : written empty_file (fun _=>None) []
| number {g} (F:file g) mark es i : written F mark es ->
    written (entry F (sort g i) (𝓤 0)) (lifted mark) (es++[ConversionWire.marker i])
| tag {g} (F:file g) mark es k : written F mark es ->
    written (entry F Symbolic.tag_code (𝓤 1)) (fin_match (Some k) mark) (es++[ConversionWire.fresh])
| identity {g} (F:file g) mark es i k : written F mark es -> mark i=Some k ->
    written (entry F (Symbolic.port_code i) (arrow i i)) (lifted mark) (es++[ConversionWire.port (abs i) (abs i)])
| citation {g} (F:file g) mark es j i k : written F mark es -> mark i=Some k -> Context.index (signature F) j=arrow i i ->
    written (entry F (atom g j) (arrow i i)) (lifted mark) (es++[ConversionWire.cite (abs j) (abs i) (abs i)]).
Lemma checked {g} (F:file g) m es : written F m es -> Symbolic.marked F m /\ checked_file F.
Proof. induction 1; [split;constructor| | | |]; destruct IHwritten as [M C].
  - split; [now apply Symbolic.mark_plain|split; auto; eexists; split;reflexivity].
  - split; [now apply Symbolic.mark_type|now apply Symbolic.tag_entry_checks].
  - split; [now apply Symbolic.mark_plain|eapply Symbolic.matching_port_checks; eauto].
  - split; [now apply Symbolic.mark_plain|split; auto; eexists;split;[reflexivity|cbn;auto]].
Qed.
Lemma no_rereads {g} (F:file g) m es : written F m es -> FileCosts.file_charges F=0.
Proof. induction 1; cbn [FileCosts.file_charges FileCosts.charges Symbolic.port_code Symbolic.tag_code]; lia. Qed.
Lemma records_bound {g} (F:file g) m es : written F m es ->
  CompactRecords.nodes (CompactRecords.library_node (CompactRefinement.encode_file F))<=1+9*length es.
Proof. induction 1; rewrite ?length_app; cbn [length]; cbn in *; lia. Qed.
Lemma entry_floor w es : length es<=ConversionWire.bytes w es.
Proof. induction es as [|[[k| |i j]|j i k] es H]; try reflexivity;
  rewrite ConversionWire.bytes_cons; cbn [length ConversionWire.write SymbolicWire.write Wire.size
    GroundCallWire.record GroundCallWire.leaf GroundCallWire.global GroundCallWire.identity
    GroundCallWire.sort GroundCallWire.pi GroundCallWire.lam GroundCallWire.form GroundCallWire.local
    SymbolicWire.classifier ConversionWire.classifier List.app fold_right]; lia. Qed.
Theorem stock_bounds {g} (F:file g) mark es xs : written F mark es ->
  CompactRecords.represents xs (CompactRefinement.encode_file F) ->
  CompactMachine.out (WordBounds.run_records xs)=true /\
  CompactMachine.visits (WordBounds.run_records xs)<=20*(2+9*length es) /\
  WordBounds.live_words (WordBounds.run_records xs)<=24*(2+9*length es).
Proof.
  intros Wt H. destruct (WordBounds.statement_length_bound xs F H) as [A [B [C _]]].
  pose proof (checked _ _ _ Wt) as [_ K]. rewrite (no_rereads _ _ _ Wt) in B.
  destruct H as [_ H]; apply (f_equal (@length _)) in H. rewrite length_map,CompactRecords.spelled_length in H.
  cbn [length] in H. pose proof (records_bound _ _ _ Wt); split; [now apply A|split;lia].
Qed.
Theorem physical_checker {g} (F:file g) mark xs w k table ps :
  (forall i,w i<=16) -> w 0=1 -> w 1=1 -> Forall PhysicalRelease.aligned ps ->
  let rs:=map PhysicalRelease.decoded ps in let es:=PhysicalRelease.export k table rs in
  Forall ConversionWire.valid rs -> written F mark es -> CompactRecords.represents xs (CompactRefinement.encode_file F) ->
  let N:=length (table++flat_map PhysicalRelease.packet_bytes ps) in
  CompactMachine.out (WordBounds.run_records xs)=true /\
  CompactMachine.visits (WordBounds.run_records xs)<=20*(2+9*(112+198*N)) /\
  WordBounds.live_words (WordBounds.run_records xs)<=24*(2+9*(112+198*N)).
Proof.
  intros width zero one aligned rs es valid Wt R N. destruct (stock_bounds _ _ _ _ Wt R) as [A [B C]].
  pose proof (PhysicalRelease.file_bytes w width zero one k table rs valid) as D.
  pose proof (PhysicalRelease.unique_source_charge table ps aligned) as Q.
  pose proof (entry_floor w es) as E. unfold ConversionWire.payload in D;
    change (36+(w (length es)+ConversionWire.bytes w es)<=112+100*PhysicalRelease.physical table rs+198*SymbolicWire.total ConversionWire.P rs) in D.
  fold rs in Q; fold N in Q. split;[exact A|split;lia].
Qed.
Print Assumptions checked.
Print Assumptions physical_checker.
