From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals ClosedTarget Streaming BlockNames PRAMClosed PRAMNames PRAMTables PRAMClassifier
 PRAMInline PRAMInlineProgram PRAMOperands PRAMRectFirst PRAMRectExact PRAMViews PRAMChecks PRAMRagged PRAMPieces PRAMPattern PRAMRows
 PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix PRAMRetain PRAMOpenEmit PRAMOpenOwners PRAMOpenResult
 PRAMStepCells PRAMProbeLevels PRAMRangePort PRAMArrows PRAMPackedOpen PRAMStepPlan.
Import ListNotations.

Definition set_expected cap:=[atrow cap 230 (load 96 (add (load 223 (cell 220)) (cell 221)))].
Definition set_arg q:=[atrow q 235 (load 98 (cell 234))].
Lemma step_phases q cap n mode:prepared q cap n mode=
 locate q mode++fringes q n++set_arg q++packed q cap++set_expected cap.
Proof. unfold prepared,set_arg,packed,set_expected;now rewrite <-app_assoc. Qed.
Lemma open_keeps q cap s d:(d<239\/249<d)->forall j,semantics (open_program q cap) s d j=s d j.
Proof. intros P;apply (PRAMRetain.outside 239 249);auto;unfold interval,open_program,owner_steps,emission,result;cbn [List.app];
 repeat constructor;cbn [PRAMRetain.target atrow port];lia. Qed.
Definition width_for m s r:=let v:=information m s r in Nat.b2n (clear v)*gap v.
Lemma step_width q n m s j:j<q->semantics (locate q m++fringes q n++set_arg q) s 217 j=width_for m s j.
Proof. intro J;unfold width_for;rewrite !semantics_cat;cbn [set_arg semantics];rewrite at_other,fringe_keep by lia;
 pose proof (locate_row q m s j J) as X;unfold located in X;tauto. Qed.
Lemma step_input q cap w text s r: r<q->word_bank w text s->
 let a:=prefix (s 217) r in let n:=s 217 r in let dst:=s 223 r in let arg:=s 234 r in
 forall arg_cells body_cells,s 233 r=length body_cells->s 235 r=length arg_cells->
 reads_at s arg arg_cells->reads_at s (s 222 r) body_cells->prefix (s 217) q<=cap->dst+n<=length text->
 let z:=semantics (packed q cap++set_expected cap) s in before (z 218) r=a /\z 218 r=a+n /\a+n<=cap /\
 inputs z r a (slice text dst n) arg_cells body_cells.
Proof.
 intros R [Tokens Tab] a n dst arg ac bc B A RArg RBody Cap Range z;set (p:=semantics (packed q cap) s).
 destruct (packed_at q cap s r ac bc n R Cap eq_refl B A RArg RBody) as [Start [End [Room [Owners [Bits [Argument Old]]]]]];
 fold p a in Start,End,Room,Owners,Bits,Argument,Old.
 assert (Z:z=semantics (set_expected cap) p) by (unfold z;now rewrite semantics_cat).
 assert (Keep:forall d,d<>230->forall j,z d j=p d j) by (intros;rewrite Z;unfold set_expected;cbn [semantics];now rewrite at_other by lia).
 assert (Len:length (slice text dst n)=n) by now apply exact_length.
 split;[destruct r;[reflexivity|cbn [before] in *;rewrite Keep by lia;exact Start]|];split;[rewrite Keep by lia;exact End|];split;[exact Room|].
 unfold inputs;rewrite Len;split;[rewrite Keep,Old by lia;reflexivity|];split;[rewrite Keep,Old by lia;exact B|];
 split;[rewrite Keep,Old by lia;exact A|];split.
 - intros j J;destruct (Owners j J) as [O F];rewrite !Keep by lia;split;[exact O|];split;[exact F|].
   rewrite Z;unfold set_expected;cbn [semantics];rewrite at_self by lia;cbn [value add cell calculate];rewrite O,F,!Old by lia;
   fold dst;rewrite Tokens,(nested_read text (rank_token 0) dst n j J Range) by lia;reflexivity.
 - split;[intros j K J;rewrite !Keep by lia;apply Bits;assumption|];rewrite Keep by lia;
   apply (read_changed p z (p 234 r) ac Argument);intros;apply Keep;lia.
Qed.
Definition row_prefix q n m:=locate q m++fringes q n++set_arg q.
Lemma prefix_keeps q n mode s d:(d<217\/262<d)->forall j,semantics (row_prefix q n mode) s d j=s d j.
Proof. intros P j;unfold row_prefix;rewrite !semantics_cat;cbn [set_arg semantics];rewrite at_other,fringe_keep,locate_keep by lia;reflexivity. Qed.
Lemma prefix_width q n mode s:prefix (semantics (row_prefix q n mode) s 217) q=prefix (width_for mode s) q.
Proof. apply prefix_agrees;intros j J;apply step_width,J. Qed.
Lemma step_result_keeps q cap n mode s d:(d<217\/262<d)->forall j,semantics (prepared q cap n mode++open_program q cap) s d j=s d j.
Proof. intros P j;rewrite semantics_cat,open_keeps,step_phases,!semantics_cat by lia;cbn [set_expected semantics];rewrite at_other by lia;
 unfold packed;rewrite semantics_cat,(PRAMRetain.outside _ _ _ d (pieces_interval cap)) by lia;
 set (p:=semantics (set_arg q) _);rewrite (proj2 (proj2 (pack_store q cap p))) by lia;unfold p;cbn [set_arg semantics];rewrite at_other,fringe_keep,locate_keep by lia;reflexivity. Qed.
Lemma step_result_guards q cap n mode s d:d=254\/d=255\/d=256->forall j,
 semantics (prepared q cap n mode++open_program q cap) s d j=semantics (row_prefix q n mode) s d j.
Proof. intros P j;rewrite semantics_cat,open_keeps,step_phases,!semantics_cat by lia;cbn [set_expected semantics];rewrite at_other by lia;
 unfold packed;rewrite semantics_cat,(PRAMRetain.outside _ _ _ d (pieces_interval cap)) by lia;
 set (p:=semantics (set_arg q) _);rewrite (proj2 (proj2 (pack_store q cap p))) by lia;unfold row_prefix;now rewrite !semantics_cat. Qed.
Lemma step_flag q cap n mode s r:r<q->let z:=semantics (prepared q cap n mode++open_program q cap) s in
 semantics (checked_steps q cap n mode) s 277 r=
 if select_step mode s r then z 254 r*z 255 r*z 256 r*z 249 r else 1.
Proof. intros R z;unfold checked_steps;rewrite app_assoc,semantics_cat;fold z;cbn [semantics];rewrite at_self by lia;
 rewrite choose_value,active_word;assert (A:select_step mode z r=select_step mode s r) by
  (unfold select_step,z;rewrite !step_result_keeps by lia;reflexivity).
 rewrite A;destruct (select_step mode s r);cbn [Nat.b2n Nat.eqb mul lit cell value calculate];lia. Qed.
Lemma bad_guard q cap n mode s r:r<q->select_step mode s r=true->clear (information mode s r)=false->
 semantics (checked_steps q cap n mode) s 277 r=0.
Proof. intros R Active Failure;rewrite step_flag by auto;rewrite Active,step_result_guards by auto;
 unfold row_prefix;rewrite !semantics_cat;cbn [set_arg semantics];rewrite at_other,fringe_keep by lia;
 pose proof (locate_row q mode s r R) as [_ [_ [G _]]];rewrite G,Failure;reflexivity. Qed.
Theorem live_step q cap w text mode s r ac bc:r<q->PRAMNames.fits w text->word_bank w text s->
 let v:=information mode s r in select_step mode s r=true->clear v=true->
 prefix (width_for mode s) q<=cap->offset v<=length text->suffix v<=length text->following v+offset v+gap v<=length text->
 s 98 (body v)=length bc->s 98 (arg v)=length ac->reads_at s (body v) bc->reads_at s (arg v) ac->
 let dst:=following v+offset v in let after:=previous v+offset v+s 98 (previous v+offset v) in
 semantics (checked_steps q cap (length text) mode) s 277 r=Nat.b2n
 (same_range w text (previous v) (following v) (offset v) &&
  generated_eq ac bc (slice text dst (gap v)) &&same_range w text after (dst+gap v) (suffix v)).
Proof.
 intros R Fits Bank v Active Gate Room K T End BS AS ReadB ReadA dst after;
 set (n:=length text);set (l:=semantics (locate q mode) s);set (f:=semantics (fringes q n) l);set (p:=semantics (row_prefix q n mode) s).
 assert (P:p=semantics (set_arg q) f) by (unfold p,row_prefix;now rewrite !semantics_cat).
 assert (L:forall d,d<217\/254<d->forall j,l d j=s d j) by (intros;apply locate_keep;assumption).
 assert (Kept:forall d,d<235\/237<d<255\/256<d<260\/262<d->d<>235->forall j,p d j=l d j) by
  (intros;rewrite P;cbn [set_arg semantics];rewrite at_other by lia;apply fringe_keep;lia).
 assert (Base:forall d,d<217\/262<d->forall j,p d j=s d j) by (intros;apply prefix_keeps;assumption).
 assert (Bp:word_bank w text p) by (destruct Bank as [X Y];split;intros;rewrite Base by lia;auto).
 assert (Bl:word_bank w text l) by (destruct Bank as [X Y];split;intros;rewrite L by lia;auto).
 pose proof (locate_row q mode s r R) as [Tail [Mid [Go [Body [BL [Arg [AL [Target Width]]]]]]]];
 fold v l in Tail,Mid,Go,Body,BL,Arg,AL,Target,Width;rewrite Gate in Go,Width;cbn [Nat.b2n Nat.mul] in Width;rewrite Nat.add_0_r in Width;
 assert (Length:p 235 r=length ac) by (rewrite P;cbn [set_arg semantics];rewrite at_self by lia;cbn [value cell];unfold f;rewrite !fringe_keep,Arg,L by lia;exact AS).
 assert (AB:reads_at p (p 234 r) ac) by (rewrite Kept,Arg by lia;eapply read_changed;[exact ReadA|intros;apply Base;lia]).
 assert (BB:reads_at p (p 222 r) bc) by (rewrite Kept,Body by lia;eapply read_changed;[exact ReadB|intros;apply Base;lia]).
 assert (BodyWidth:p 233 r=length bc) by (rewrite Kept,BL,L by lia;exact BS).
 assert (Count:prefix (p 217) q<=cap) by (unfold p;rewrite prefix_width;exact Room).
 assert (LT:p 217 r=gap v) by (rewrite Kept by lia;exact Width).
 assert (At:p 223 r=dst) by (rewrite Kept by lia;exact Target).
 set (g:=semantics (packed q cap++set_expected cap) p);set (z:=semantics (open_program q cap) g).
 assert (Init:semantics (prepared q cap n mode) s=g) by
  (rewrite step_phases;unfold g,p,row_prefix;now rewrite !semantics_cat).
 destruct (step_input q cap w text p r R Bp ac bc BodyWidth Length AB BB Count ltac:(rewrite LT,At;exact End)) as [Start [Last [Size Inputs]]];
 fold g in Start,Last,Inputs;rewrite LT,At in Inputs;rewrite LT in Last,Size.
 assert (SizeMid:length (slice text dst (gap v))=gap v) by (apply exact_length;exact End).
 assert (O:z 249 r=Nat.b2n (generated_eq ac bc (slice text dst (gap v)))).
 { unfold z;apply open_row;[exact R|rewrite Start,SizeMid;exact Last|rewrite Start,SizeMid;exact Size|rewrite Start;exact Inputs]. }
 assert (Sel:l 3 r=offset v) by (rewrite L by lia;reflexivity).
 destruct (fringe_values q w text l r R Fits Bl ltac:(rewrite Sel;exact K) ltac:(rewrite Tail;exact T)) as [Front Back];fold n f in Front,Back;
 rewrite Sel,!L in Front by lia;rewrite Sel,Tail,Target,Mid,!L in Back by lia;
 assert (Prev:S (s 40 r)=previous v) by reflexivity;assert (Next:S r=following v) by reflexivity;
 rewrite Prev,Next in Front;rewrite Prev in Back;fold dst after in Back.
 rewrite step_flag,Active by auto;set (all:=semantics (prepared q cap n mode++open_program q cap) s);
 assert (Out:all 249 r=z 249 r) by (unfold all,z;now rewrite semantics_cat,Init).
 assert (G:all 254 r=1) by (unfold all;rewrite step_result_guards by auto;fold p;rewrite Kept,Go by lia;reflexivity).
 assert (Read:forall j,j=255\/j=256->all j r=f j r) by
   (intros;unfold all;rewrite step_result_guards by auto;fold p;rewrite P;cbn [set_arg semantics];apply at_other;lia).
 rewrite G,Out,O,(Read 255),(Read 256),Front,Back by auto;fold dst;
 destruct (same_range w text (previous v) (following v) (offset v)),(same_range w text after (dst+gap v) (suffix v)),(generated_eq ac bc (slice text dst (gap v)));reflexivity.
Qed.
