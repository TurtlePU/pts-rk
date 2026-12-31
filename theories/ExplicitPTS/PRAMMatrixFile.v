From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMRadix PRAMProgram PRAMState MachineRun PRAMBatch
 PRAMColumns PRAMExpressions PRAMKernels PRAMMatrix PRAMProbeLevels PRAMPacking PRAMDirectory PRAMDispatch
 RAMForestDirectory RAMScopeLanes CompactScope CompactRecords.
Import ListNotations.

Lemma body_count (fs:catalog):length fs<=body_mass fs.
Proof. unfold body_mass;induction fs;cbn [length fold_right] in *;lia. Qed.
Lemma sum_body fs:prefix (fun j=>body_size (nth j fs None)) (length fs)<=body_mass fs.
Proof. unfold body_mass;induction fs;[cbn;auto|cbn [length];rewrite prefix_shift;cbn [nth fold_right] in *;lia]. Qed.
Definition table xs f:=directory xs (declared xs f) (entries f).
Lemma table_count xs f:length (table xs f)=entries f.
Proof. unfold table,directory;now rewrite length_map,length_seq. Qed.
Lemma physical_columns xs f s:represents xs f->prefix_ok xs s 55->
 let fs:=table xs f in let n:=length xs in
 s 46 0=length fs /\length fs<=n /\
 (forall j,j<length fs ->s 51 j=dom_size (nth j fs None) /\s 52 j=body_size (nth j fs None)) /\
 (forall j,j<n->(s 53 j,s 54 j)=site_at xs j).
Proof.
 intros X [_ [_ [_ [Count C]]]] fs n;pose proof (directory_budget xs f X) as [B _];fold fs in B.
 assert (G:length fs<=n) by (eapply Nat.le_trans;[apply body_count|exact B]).
 split;[unfold fs;rewrite table_count,Count;now apply file_count|]. split;[exact G|];split.
 - intros j J;pose proof (row_lookup xs (declared xs f) (entries f) j ltac:(now rewrite <- (table_count xs f))) as Row;fold fs in Row.
   pose proof (directory_row xs f j dom_len X ltac:(now rewrite <-(table_count xs f))) as D;
   pose proof (directory_row xs f j cod_len X ltac:(now rewrite <-(table_count xs f))) as E.
   rewrite (C 51 ltac:(lia)),(C 52 ltac:(lia));unfold absent;rewrite (proj2 (Nat.ltb_lt j (length xs)) ltac:(unfold n in G;lia)).
   change (output_table xs 51 j) with (column_value xs dom_len j);change (output_table xs 52 j) with (column_value xs cod_len j);
   change (nth_error fs j=Some (PRAMDirectory.row xs (declared xs f) j)) in Row;rewrite D,E,(nth_error_nth fs _ None Row);destruct (PRAMDirectory.row xs (declared xs f) j);split;reflexivity.
 - intros j J;unfold n in J;rewrite (C 53 ltac:(lia)),(C 54 ltac:(lia));unfold absent;rewrite (proj2 (Nat.ltb_lt _ _) J);cbn [output_table];now destruct (site_at xs j).
Qed.
Lemma body_total xs f s b:represents xs f->prefix_ok xs s 55->length xs<=b->
 prefix (body_weights s) b<=length xs.
Proof.
 intros X K B;destruct (physical_columns xs f s X K) as [G [Size [Fields Sites]]].
 set (fs:=table xs f) in *;pose proof (sum_body fs) as Tax;pose proof (directory_budget xs f X) as [Budget _];change (body_mass fs<=length xs) in Budget.
 replace b with (length fs+(b-length fs)) by lia;rewrite prefix_block.
 assert (U:prefix (body_weights s) (length fs)=prefix (fun j=>body_size (nth j fs None)) (length fs)).
 { apply prefix_agrees;intros j J;unfold body_weights;rewrite G,(proj2 (Nat.ltb_lt _ _) J);apply Fields,J. }
 assert (Z:prefix (fun j=>body_weights s (length fs+j)) (b-length fs)=0).
 { rewrite <- (Nat.mul_0_r (b-length fs)),<-prefix_constant;apply prefix_agrees;intros j J;unfold body_weights;
   now rewrite G,(proj2 (Nat.ltb_ge (length fs+j) (length fs)) ltac:(lia)). }
 lia.
Qed.
Lemma power_band n:n<=stride (scan_depth n)<=2*(n+1).
Proof. split;[apply covers|]. unfold stride,scan_depth;rewrite Nat.pow_succ_r';destruct n as [|n];[cbn;lia|];
 pose proof (Nat.log2_spec (S n) ltac:(lia));lia. Qed.
Lemma layout_duration bits h:duration (layout bits h)<=
  2500*(bits+scan_depth (stride bits)+1).
Proof.
 unfold layout,coords,header;cbv beta iota zeta delta [List.app duration fold_right ticks weight formula atrow];
 rewrite shift_size;cbn [size cell directory_count row_src row_tgt row_width add sub mul lit lt le eq choose];lia.
Qed.
Theorem file_matrix xs f s:represents xs f->prefix_ok xs s 55->
 let n:=length xs in let e:=scan_depth n in let h:=S (Nat.sqrt n) in let b:=stride e in
 let rate:=2500*(e+scan_depth b+1) in let q:=row_count e h in let cs:=command_list 220 (layout e h) in let out:=run cs s in
 Forall legal_stage (history cs s) /\effort cs<=2*(n+1)*(h+1)*rate /\time cs<=rate /\
 (forall j,j<q->out 215 j=fst (row_keys s e h j) /\out 216 j=snd (row_keys s e h j) /\out 217 j=lane_count s e h j) /\
 prefix (out 217) q<=3*(n+1)*h.
Proof.
 intros X K n e h b rate q cs out;destruct (matrix_execute e h s) as [G [W [T [Values Room]]]];
 fold q cs out b in G,W,T,Values,Room.
 destruct (power_band n) as [A B];fold e b in A,B;pose proof (body_total xs f s b X K A).
 pose proof (layout_duration e h) as D;fold b rate in D;assert (Q:q<=2*(n+1)*(h+1)) by (unfold q,row_count;fold b;nia).
 split;[exact G|];split;[eapply Nat.le_trans;[exact W|now apply Nat.mul_le_mono]|];split;[lia|];split;[exact Values|nia].
Qed.
Lemma physically_big xs f s h:represents xs f->prefix_ok xs s 55->
 forall j,PRAMMatrix.flag s h j=big_flag h (table xs f) j.
Proof.
 intros X D;destruct (physical_columns xs f s X D) as [G [Size [Fields Sites]]].
 set (fs:=table xs f) in *;intro j;unfold PRAMMatrix.flag,big_flag;rewrite G;
 destruct (Nat.ltb_spec j (length fs)) as [In|Out];cbn [Nat.b2n Nat.mul].
 - rewrite (proj1 (Fields j In));destruct (_<?_);reflexivity.
 - rewrite nth_overflow by lia;cbn [dom_size];destruct h;reflexivity.
Qed.
Lemma rank_before xs f s h j:represents xs f->prefix_ok xs s 55->j<=length (table xs f)->
 prefix (PRAMMatrix.flag s h) j=big_number h (table xs f) j.
Proof. intros X D J;unfold big_number;rewrite scan_exclusive by auto;apply prefix_agrees;auto using physically_big. Qed.
Lemma big_inverse xs f s bits h j:represents xs f->prefix_ok xs s 55->
 let fs:=table xs f in let rank:=big_number h fs j in
 j<length fs->length fs<=stride bits->h<dom_size (nth j fs None)->big_id s bits h rank=j.
Proof.
 intros X D fs rank J B Big;pose proof (rank_before xs f s h j X D ltac:(change (j<=length fs);lia)) as R;fold fs rank in R.
 destruct (owner_spec (stride bits) (S rank) (PRAMMatrix.flag s h) rank ltac:(lia)) as [_ [At _]].
 unfold big_id;change (ticket (stride bits) (S rank) (PRAMMatrix.flag s h) rank=j);apply (proj2 (At j ltac:(lia)));cbn [prefix].
 rewrite R,(physically_big xs f s h X D j);fold fs;unfold big_flag;rewrite (proj2 (Nat.ltb_lt _ _) Big);lia.
Qed.
Definition before_count idx:=choose idx (load 211 (sub idx (lit 1))) (lit 0).
Definition selector b h:=let src:=cell 53 in let tgt:=cell 54 in let body:=load 52 src in
 choose (le body (lit h)) (add (lit 1) index) (mul (le body (load 51 tgt))
  (add (lit 1) (add (mul (add (before_count tgt) (lit 1)) (lit b)) src))).
Definition selected bits h s k:=let b:=stride bits in let src:=s 53 k in let tgt:=s 54 k in let body:=s 52 src in
 if body<=?h then Some k else if body<=?s 51 tgt then Some ((1+prefix (PRAMMatrix.flag s h) tgt)*b+src) else None.
Lemma layout_keep bits h s p:p<211->forall i,semantics (layout bits h) s p i=s p i.
Proof. intros P i;unfold layout;rewrite PRAMProbeLevels.semantics_cat;unfold coords;cbn [semantics];rewrite !at_other by lia;
 apply (proj2 (proj2 (header_exact bits h s)));lia. Qed.
Lemma layout_prefix bits h s i:i<stride bits->semantics (layout bits h) s 211 i=prefix (PRAMMatrix.flag s h) (S i).
Proof. intro I;unfold layout;rewrite PRAMProbeLevels.semantics_cat;unfold coords;cbn [semantics];rewrite !at_other by lia;
 apply (proj1 (header_exact bits h s));assumption. Qed.
Lemma selection_execute bits h s k:s 54 k<=stride bits->
 let z:=semantics (layout bits h) s in
 value z k (selector (stride bits) h)=match selected bits h s k with Some j=>S j|None=>0 end.
Proof.
 intros T z;unfold selector;rewrite !choose_value,!le_word;cbn [value lit cell];cbn [add sub mul lit value cell calculate];unfold before_count;rewrite ?choose_value;cbn [add sub mul lit value cell calculate];
 unfold z;rewrite !layout_keep by lia;fold z.
 assert (P:(if s 54 k=?0 then 0 else z 211 (s 54 k-1))=prefix (PRAMMatrix.flag s h) (s 54 k)).
 { destruct (s 54 k) as [|j];[reflexivity|cbn [Nat.eqb];rewrite Nat.sub_succ,Nat.sub_0_r;apply layout_prefix;lia]. }
 rewrite P,le_word;cbn [cell value];unfold z;rewrite !layout_keep by lia;unfold selected;destruct (s 52 (s 53 k)<=?h),(s 52 (s 53 k)<=?s 51 (s 54 k));cbn [Nat.b2n Nat.eqb];nia.
Qed.
Theorem selected_pair xs f s k src tgt:represents xs f->prefix_ok xs s 55->
 let fs:=table xs f in let n:=length xs in let e:=scan_depth n in let h:=S (Nat.sqrt n) in let b:=stride e in
 k<n->site_at xs k=(src,tgt)->src<length fs->tgt<length fs->
 let body:=body_size (nth src fs None) in let dom:=dom_size (nth tgt fs None) in
 if body<=?dom then exists j,selected e h s k=Some j /\j<row_count e h /\row_keys s e h j=(src,tgt) /\lane_count s e h j=body
 else (selected e h s k=None \/ exists j,selected e h s k=Some j /\lane_count s e h j=0).
Proof.
 intros X D fs n e h b K Site S T body dom;destruct (physical_columns xs f s X D) as [G [Size [Fields Sites]]];
 fold fs n in G,Size,Fields,Sites;pose proof (Sites k K) as SK;rewrite Site in SK;injection SK as SI TI.
 destruct (Fields src S) as [_ Body];destruct (Fields tgt T) as [Dom _];fold body in Body;fold dom in Dom;unfold selected;fold b;rewrite SI,TI,Body,Dom.
 destruct (power_band n) as [N Box];fold e b in N,Box.
 assert (SF:row_keys s e h k=(src,tgt)) by (unfold row_keys;fold b;rewrite Nat.div_small by lia;cbn [Nat.eqb];now rewrite SI,TI).
 assert (Val:forall r,row_keys s e h r=(src,tgt)->lane_count s e h r=
    if (body<=?dom) && (negb (r/b=?0) || (body<=?h)) then body else 0).
 { intros r V;unfold lane_count;rewrite V;rewrite G,Body,Dom,(proj2 (Nat.ltb_lt _ _) S),(proj2 (Nat.ltb_lt _ _) T);reflexivity. }
 destruct (Nat.leb_spec body dom) as [Fits|Larger]; destruct (Nat.leb_spec body h) as [Small|Large].
 - exists k;split;auto;split;[unfold row_count;fold b;nia|];split;auto;rewrite (Val k SF),?orb_true_r;reflexivity.
 - set (rank:=prefix (PRAMMatrix.flag s h) tgt);assert (Rank:rank=big_number h fs tgt) by (apply rank_before with (xs:=xs) (f:=f);auto;change (tgt<=length fs);lia).
   assert (Inv:big_id s e h rank=tgt) by (rewrite Rank;apply (big_inverse xs f s e h tgt X D T);[fold fs b;lia|fold fs dom;lia]).
   assert (RankBound:rank<h).
   { pose proof (index_big h fs tgt (nth tgt fs None) (nth_error_nth' _ None T) ltac:(unfold dom in *;lia)) as F.
     assert (R:big_number h fs tgt<length (select_big h fs)) by (apply nth_error_Some;rewrite F;discriminate).
     pose proof (dom_big_count h fs);pose proof (directory_budget xs f X) as [_ C];change (domain_mass fs<=n) in C;pose proof (Nat.sqrt_spec n).
     unfold h in *;nia. }
   set (j:=((1+rank)*b+src));exists j;split;[reflexivity|];split;[unfold j,row_count;fold b;nia|].
   assert (Band:j/b=1+rank /\j mod b=src).
   { unfold j;replace ((1+rank)*b+src) with (src+(1+rank)*b) by lia;rewrite Nat.div_add by lia;
     rewrite Nat.Div0.mod_add,Nat.mod_small,Nat.div_small by lia;lia. }
   destruct Band as [Band Id];assert (J:row_keys s e h j=(src,tgt)).
   { unfold row_keys;fold b;rewrite Band,Id;cbn [Nat.add Nat.eqb];rewrite Nat.sub_succ,Nat.sub_0_r;now rewrite Inv. }
   split;auto;rewrite (Val j J),Band;reflexivity.
 - right;exists k;split;auto;rewrite (Val k SF);reflexivity.
 - left;reflexivity.
Qed.
