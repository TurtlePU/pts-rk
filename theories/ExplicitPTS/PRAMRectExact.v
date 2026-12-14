From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals PRAMPattern PRAMRows PRAMCompare PRAMNames PRAMTables PRAMClosed PRAMClassifier
 PRAMClassifyProgram PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix PRAMRagged
 PRAMProbeLevels PRAMCandidate PRAMChecks PRAMRetain PRAMRectangle PRAMRectFirst PRAMRectMiddle PRAMRectEnd PRAMExpand.
Import ListNotations.

Definition memory_image w top rows sizes (s:store):=let text:=section_text rows in let n:=length rows in
 word_bank w text s /\ minima n top (map (binder_level top) rows) s /\
 forall i,i<n->s 97 i=nth i (map snd rows) 0 /\s 98 i=nth i sizes 0.
Lemma position_in ps:candidate_pos ps<=length ps.
Proof. rewrite candidate_pos_exact;pose proof (hole_position_character ps);destruct (PairSchedule.hole_position ps);intuition lia. Qed.
Definition selected_address target ps:=let p:=candidate_pos ps in if p=?length ps then target else target+p.
Definition selected_length ends target t ps:=if candidate_pos ps=?length ps then t else nth (selected_address target ps) ends 0.
Lemma mode_field w top rows ends target len ps:
 0<length ps->let p:=candidate_pos ps in let atp:=selected_address target ps in let v:=selected_length ends target len ps in
 let answer:=classify_ranges w top rows ends target len ps in
 (if row_check w (section_text rows) target len atp v ps
  then candidate_tag top (map (binder_level top) rows) p (length ps) len atp v (nth atp (map snd rows) 0) else 0)=field answer 0 /\
 (field answer 0=2->field answer 1=atp /\field answer 2=v).
Proof.
 intros P p a v ans;cbv beta iota zeta delta [ans classify_ranges candidate_tag a v selected_address selected_length];fold p;
 rewrite (proj2 (Nat.eqb_neq (length ps) 0) ltac:(lia));destruct (p=?length ps);
 repeat match goal with |-context[if ?guard then _ else _]=>destruct guard eqn:? end;
 cbn [field andb Nat.eqb] in *;intuition congruence.
Qed.
Lemma tails_keep q cap n s p:p<239 \/242<p->forall i,semantics (final_phases q cap n) s p i=s p i.
Proof. intro P;apply (PRAMRetain.outside 239 242);auto;unfold interval,final_phases,expansions,finish;cbn [List.app];fixed_list;cbv beta iota zeta delta [target atrow port];lia. Qed.
Theorem rectangular_answer q cap w top rows ends s r ps:
 let n:=length rows in let target:=s 223 r in let t:=s 224 r in let text:=section_text rows in
 r<q->prefix (s 217) q<=cap->0<length ps<=t->length ps=s 217 r->
 target+t<=n->indices_valid rows ends target t->body_words s r ps->
 PRAMNames.fits w text->memory_image w top rows ends s->
 let cs:=row_run q cap n in let z:=run cs s in let result:=classify_ranges w top rows ends target t ps in
 z 242 r=field result 0 /\(field result 0=2->z 234 r=field result 1 /\z 235 r=field result 2).
Proof.
 intros n target t text R Room Live Length Range Index Words Fits [Bank [Minima Cells]] cs z result.
 assert (N:length text=n) by (unfold text,section_text;apply length_map).
 set (u:=semantics (prefix_phases q cap) s);set (v:=semantics (metadata q n) u).
 set (last:=semantics (final_phases q cap n) v).
 assert (Machine:below 340 z last).
 { destruct (rectangular_run q cap n s) as [_ [A _]];unfold z,cs,last,v,u;
   replace (compare_rows q cap n) with (prefix_phases q cap++metadata q n++final_phases q cap n) in A
    by (unfold compare_rows,prefix_phases,metadata,final_phases;rewrite <-!app_assoc;reflexivity).
   now rewrite !semantics_cat in A. }
 assert (U:forall p,p<218 \/221<p<225 \/232<p->forall i,u p i=s p i) by (intros;apply initial_keep;auto).
 assert (V:forall p,p<233 \/238<p->forall i,v p i=u p i) by (intros;apply metadata_keep;auto).
 destruct (prepared_row q cap s r ps R Room Length Words) as [Pos [Start [Stop Slots]]];fold u in Pos,Start,Stop,Slots.
 set (p:=candidate_pos ps);set (a:=selected_address target ps);set (len:=selected_length ends target t ps).
 assert (Addr:candidate_address u r=a) by (unfold candidate_address,a,selected_address;rewrite Pos,!U,<-Length by lia;reflexivity).
 assert (Valid:0<len /\a+len<=n).
 { unfold len,a,selected_length,selected_address;destruct (Nat.eqb_spec (candidate_pos ps) (length ps)) as [E|E];[lia|].
   apply Index;pose proof (position_in ps);lia. }
 assert (Len:candidate_length u r=len).
 { unfold candidate_length,len,selected_length;rewrite Pos,U,<-Length by lia;rewrite Addr,U by lia;fold a.
   destruct (candidate_pos ps=?length ps);[reflexivity|apply (proj2 (Cells a ltac:(lia)))]. }
 assert (Bound:Nat.log2 len<=scan_depth n) by (unfold scan_depth;pose proof (Nat.log2_le_mono len n ltac:(lia));lia).
 assert (M:minima n top (map (binder_level top) rows) u) by (intros h j H J;rewrite U by lia;apply Minima;auto).
 pose proof (prepared_candidate q n top (map (binder_level top) rows) u r R) as Get;cbv zeta in Get;rewrite Addr,Len in Get.
 destruct (Get Bound M ltac:(intros;exact Valid)) as [At [Size [Log [Pow Tag]]]];fold v in At,Size,Log,Pow,Tag.
 rewrite Pos,!U,<-Length in Tag by lia;fold p target t in Tag;rewrite (proj1 (Cells a ltac:(lia))) in Tag.
 assert (WordBank:word_bank w text v).
 { destruct Bank as [Tok Table];split;intros;rewrite V,U by lia;auto. }
 set (origin:=prefix (s 217) r).
 assert (Begin:before (v 218) r=origin) by (destruct r;[reflexivity|cbn [before] in *;rewrite V by lia;exact Start]).
 assert (Occupy:origin+length ps<=cap) by (pose proof (prefix_mono (s 217) (S r) q ltac:(lia));unfold origin;cbn [prefix] in H;lia).
 assert (Out:last 242 r=if row_check w text target t a len ps then v 238 r else 0).
 { unfold last;rewrite <-N;pose proof (checked_row q cap text w v r ps) as C;cbv zeta in C;rewrite Begin,At,Size in C;
   rewrite (V 218),(V 223),(V 224),Stop,(U 223),(U 224) in C by lia;fold origin target t in C;
   apply C;auto;[intros k K;rewrite !V by lia;apply Slots,K|now rewrite N]. }
 pose proof (mode_field w top rows ends target t ps ltac:(lia)) as [Mode Fields];fold p a len text result in Mode,Fields.
 split;[rewrite (Machine 242 ltac:(lia)),Out,Tag;exact Mode|];intros Two;destruct (Fields Two) as [A B];
 rewrite (Machine 234 ltac:(lia)),(Machine 235 ltac:(lia));unfold last;rewrite !tails_keep by lia;congruence || (split;congruence).
Qed.
