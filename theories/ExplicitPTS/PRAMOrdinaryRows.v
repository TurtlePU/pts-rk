From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals ClosedTarget Streaming PRAMClosed PRAMNames PRAMTables PRAMClassifier
 PRAMInline PRAMInlineProgram PRAMOperands PRAMRectFirst PRAMRectExact PRAMViews PRAMChecks PRAMRagged PRAMPieces PRAMPattern PRAMRows
 PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix PRAMRetain PRAMOpenEmit PRAMOpenResult
 PRAMPackedOpen PRAMWords PRAMWordEval PRAMOrdinary PRAMDescriptors PRAMProbeLevels.
Import ListNotations.

Definition width_at (s:store) r:=if (s 320 r=?3)&&((s 321 r=?3)||(s 321 r=?4))
 then width_formula s (s 324 r) (s 325 r) (s 326 r) else 0.
Lemma widths_fetched q s i:i<q->semantics (prepare_rows q) s 217 i=width_at s i.
Proof. intro I;rewrite ordinary_width by exact I;unfold width_at,target_length;rewrite evaluate_formula_size;reflexivity. Qed.
Lemma rows_inputs q s d:(d<217\/235<d)->forall j,semantics (prepare_rows q) s d j=s d j.
Proof. intros D;apply (PRAMRetain.outside 217 235);auto;unfold interval,prepare_rows;repeat constructor;cbn [target atrow port];lia. Qed.
Lemma width_kept m p x:(forall i,p 98 i=m 98 i)->width_word p x=width_word m x.
Proof. intros H;unfold width_word;destruct (_=?0);auto. Qed.
Lemma word_kept m p x k:(forall i,p 96 i=m 96 i)->read_word p x k=read_word m x k.
Proof. intros H;unfold read_word;destruct (_=?0);auto. Qed.
Lemma relative_kept m p x k:(forall i,p 97 i=m 97 i)->read_depth p x k=read_depth m x k.
Proof. intros H;unfold read_depth;destruct (_=?0);auto;now rewrite !H. Qed.
Lemma fword_kept m p x y z k:(forall i,p 96 i=m 96 i)->(forall i,p 98 i=m 98 i)->read_formula p x y z k=read_formula m x y z k.
Proof. intros A B;unfold read_formula;repeat rewrite (width_kept m p _ B);repeat rewrite (word_kept m p _ _ A);reflexivity. Qed.
Lemma row_params q s r:r<q->let z:=semantics (prepare_rows q) s in let weak:=s 321 r=?3 in
 let base:=if weak then s 322 r else s 323 r in
 z 222 r=s 322 r/2 /\z 233 r=(if weak then 1 else width_word s (s 322 r)) /\ z 234 r=base/2 /\z 235 r=width_word s base.
Proof.
 intros R z weak base;unfold z,prepare_rows;cbn [semantics];unfold weak,base;
 repeat first [progress cbn [has_tag eq cell lit value calculate] |rewrite evaluate_size|rewrite choose_value|
   match goal with |-context[step (atrow ?q ?p ?e) ?mem ?d ?j]=>first
   [rewrite (at_other q p e mem d j ltac:(lia))|rewrite (at_self q p e mem j ltac:(lia))] end|
   match goal with |-context[width_word (step ?u ?mem) ?x]=>rewrite (width_kept mem (step u mem) x ltac:(intro j;apply at_other;lia)) end];
 destruct (s 321 r=?3);cbn [Nat.eqb Nat.b2n];auto.
Qed.
Lemma slots_kept cap s d:(d<227\/230<d\/d=229)->forall j,semantics (prepare_slots cap) s d j=s d j.
Proof. intros D j;unfold prepare_slots;cbn [semantics];rewrite !at_other by lia;reflexivity. Qed.
Lemma slots_read cap p i r j:i<cap->p 220 i=r->p 221 i=j->
 let z:=semantics (prepare_slots cap) p in let weak:=p 321 r=?3 in
 z 228 i=(if weak then 0 else p 228 i) /\z 227 i=(if weak then p 323 r else p 227 i) /\
 z 230 i=read_formula p (p 324 r) (p 325 r) (p 326 r) j.
Proof.
 intros I Own Off z weak;set (a:=step (atrow cap 228 (choose weak_at (lit 0) (cell 228))) p);
 set (b:=step (atrow cap 227 (choose weak_at (load 323 (cell 220)) (cell 227))) a);
 assert (Keep:forall d,d<>227->d<>228->forall k,b d k=p d k) by (intros;unfold b,a;rewrite !at_other by lia;reflexivity).
 unfold z,prepare_slots;cbn [semantics];fold a b;
 split;[rewrite at_other by lia;unfold b,a;rewrite at_other,at_self by lia;rewrite choose_value;cbn [value weak_at eq cell lit calculate];rewrite Own;unfold weak;destruct (p 321 r=?3);reflexivity|];split.
 - rewrite at_other by lia;unfold b;rewrite at_self by lia;rewrite choose_value;cbn [value weak_at eq cell lit calculate];unfold a;rewrite !at_other,Own by lia;
   unfold weak;destruct (p 321 r=?3);reflexivity.
 - rewrite at_self by lia;unfold expected_at;rewrite evaluate_formula_word;cbn [cell value];rewrite !Keep,Own,Off by lia;
   apply fword_kept;intros;apply Keep;lia.
Qed.
Definition setup_open q cap:=prepare_rows q++packed q cap++prepare_slots cap.
Lemma ordinary_setup q cap:ordinary q cap=setup_open q cap++PRAMOpenOwners.owner_steps cap++emission cap++after_emit cap++result q cap++[atrow q 276 (cell 249)].
Proof. unfold ordinary,setup_open,packed;now rewrite <-!app_assoc. Qed.
