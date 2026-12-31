From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget CompactViews CompactMachine CompactScope ParallelJudgments NetBits CompactRecords RecordCodec PRAMBudget.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixSortedRead SparseViewNames RadixVerdictRoots RadixVerdictCatalog RadixVerdictFile.
From PTSrk.ExplicitPTS.research Require RadixAddressed RadixOperands RadixLevelGather RadixStoredRead RadixCatalog
 RadixCatalogCost RadixPaddedGather RadixScatterNextInputs.
Import ListNotations.
Set Implicit Arguments.
Local Abbreviation coord:=RadixScatterNextInputs.field_for_words.
Local Abbreviation name:=RadixCatalogCost.field_bits.
Lemma selected_bounds ts z:fst z<length ts->let u:=entry ts z in let s:=RadixCatalog.operands_size ts in
 extent_of u<=2*(S s) /\ RadixLevelGather.site_limit(site_of u)<=6*(S s).
Proof.
 destruct z as [id v];intros Size u s;change (id<length ts) in Size.
 destruct(nth_error ts id)as [x|]eqn:E;[|apply nth_error_None in E;lia].
 destruct(@RadixCatalog.locate_input ts 0 id x E)as [pos L].
 destruct(@RadixCatalog.directory_select (RadixCatalog.operands_size ts)(RadixCatalog.located 0 ts)0 id x pos v L)
 as [base [Dir [i [Off V]]]];cbn [Nat.add]in Off.
 change(nth_error(RadixCatalog.atlas_views ts)i=Some(RadixComparison.view_of v x pos s))in V.
 assert(I:i<length(RadixCatalog.padded_atlas ts)).
 { unfold RadixCatalog.padded_atlas;rewrite length_map;apply nth_error_Some;congruence. }
 pose proof(proj1(RadixPaddedGather.catalog_limits ts))as Count;fold s in Count.
 unfold u,entry,chosen_id;cbn [fst snd];rewrite Dir,<-Off;cbn [extent_of site_of];split.
 - replace (nth i(RadixCatalog.atlas_views ts)[])with(RadixComparison.view_of v x pos s)by(symmetry;exact(@nth_error_nth _ _ _ _ [] V)).
   eapply Nat.le_trans;[exact(@RadixCatalog.catalog_fits ts id x pos v L)|apply RadixPaddedGather.power_cover].
 - unfold resolve;destruct(alias _ _ _ _)as [p|];cbn [RadixLevelGather.site_limit].
   + unfold canonical;eapply Nat.le_trans;[apply Nat.le_min_r|rewrite RadixPaddedGather.data_length;fold s;lia].
   + lia.
Qed.
Lemma ceilings b q:let m:=NetBits.exponent q in 2*(q+1)<2^name b q /\ 6*(q+1)<2^coord q.
Proof.
 intros m;pose proof(NetBits.exponent_pos q)as M;pose proof(proj2(NetBits.ex_bound q))as E;fold m in M,E.
 assert(F:2^(m+2)<=2^name b q)by(apply Nat.pow_le_mono_r;[lia|unfold name;fold m;nia]).
 assert(C:2^(m+3)<=2^coord q)by(apply Nat.pow_le_mono_r;[lia|unfold coord;fold m;lia]).
 rewrite !Nat.pow_add_r in F,C;change(2^2)with 4 in F;change(2^3)with 8 in C;lia.
Qed.
Lemma guard_fits b q v:fits(name b q)(coord q)(guard v).
Proof. destruct(ceilings b q);unfold fits,guard;destruct v;cbn [fst snd site_of extent_of RadixLevelGather.site_limit];lia. Qed.
Lemma selection_fits ts q b id jd v:RadixCatalog.operands_size ts<=q->id<length ts->jd<length ts->
 fits(name b q)(coord q)(selected ts id jd v).
Proof. intros M I J;destruct(@selected_bounds ts(id,v)I)as [X Y],(@selected_bounds ts(jd,v)J)as [Z W],(ceilings b q)as [F C].
 unfold selected,pair_entry,fits;cbn [fst snd];lia. Qed.
Lemma row_fits ts q b flags r e c:RadixCatalog.operands_size ts<=q->RadixAddressed.names_request ts r e->
 fits(name b q)(coord q)(prepare_row ts flags r e c).
Proof. intros M;destruct r as [src|src dest t|a b0|v];try(intros _;apply guard_fits).
 destruct src as [o [[x|n x|u v]|]|rk];try(intros _;apply guard_fits).
 destruct dest;try(intros _;apply guard_fits). intros [i [j [-> [I J]]]].
 unfold prepare_row;destruct(nth i flags false);[destruct c|];try apply guard_fits;apply selection_fits;try assumption;apply nth_error_Some;congruence.
Qed.
Lemma rows_fit ts q b flags rs es:RadixCatalog.operands_size ts<=q->Forall2(RadixAddressed.names_request ts)rs es->
 forall cs,Forall(fits(name b q)(coord q))(rows ts flags rs es cs).
Proof. intros M F;induction F;intros [|c cs];cbn [rows].
 - constructor.
 - constructor;[apply guard_fits|constructor].
 - constructor;[apply guard_fits|constructor].
 - constructor;[eapply row_fits;eassumption|apply IHF]. Qed.
Theorem prepared_width lib q b:RadixCatalog.operands_size(RadixOperands.file_operands lib)<=q->
 Forall(fits(name b q)(coord q))(prepared lib).
Proof. intro M;unfold prepared;constructor;[apply guard_fits|].
 pose proof(@RadixAddressed.file_slots lib 0 (RadixOperands.file_operands lib) (fun i x H=>H))as [_ [_ Names]];
 eapply rows_fit;assumption.
Qed.
Theorem serial ws lib b:CompactRecords.parse(RecordCodec.records ws)=Some lib-> let q:=length ws in
 Forall(fits(name b q)(coord q))(prepared lib) /\
 length(prepared lib)<=S q /\ length(prepared lib)<=2^NetBits.exponent q.
Proof. intros P q;pose proof(@CompactRecords.parse_storage _ _ P)as S;unfold RecordCodec.records in S;rewrite length_map,length_seq in S;
 fold q in S. assert(D:4*(q/4)<=q)by(apply Nat.mul_div_le;lia).
 pose proof(RadixOperands.file_operand_budget lib)as Pool;split;[apply prepared_width;lia|].
 rewrite RadixVerdictFile.count;pose proof(PRAMBudget.file_requests lib)as K;pose proof(proj2(NetBits.ex_bound q));lia.
Qed.
Print Assumptions serial.
