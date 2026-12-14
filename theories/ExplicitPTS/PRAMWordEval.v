From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals ClosedTarget Streaming PRAMClosed PRAMNames PRAMTables PRAMClassifier
 PRAMInline PRAMOperands PRAMRectExact PRAMViews PRAMChecks PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels
 PRAMAtomic PRAMPieces PRAMWords PRAMWordViews PRAMPackedOpen PRAMDispatch PRAMMatrix.
Import ListNotations.

Definition width_word (s:store) x:=if x-2*(x/2)=?0 then s 98 (x/2) else 1.
Definition read_word (s:store) x k:=if x-2*(x/2)=?0 then s 96 (x/2+k) else 4*(x/2).
Definition read_depth (s:store) x k:=if x-2*(x/2)=?0 then s 97 (x/2+k)-s 97 (x/2) else 0.
Definition width_formula (s:store) tag x y:=if tag=?0 then width_word s x else 1+(width_word s x+width_word s y).
Definition read_formula (s:store) tag x y j:=let k:=j-1 in if tag=?0 then read_word s x j else
 if j=?0 then 3 else if k<?width_word s x then read_word s x k else read_word s y (k-width_word s x).
Lemma evaluate_size s i e:value s i (bsize e)=width_word s (value s i e).
Proof. unfold bsize;rewrite choose_value;reflexivity. Qed.
Lemma evaluate_word s i e j:value s i (bword e j)=read_word s (value s i e) (value s i j).
Proof. unfold bword;rewrite choose_value;reflexivity. Qed.
Lemma evaluate_depth s i e j:value s i (bdepth e j)=read_depth s (value s i e) (value s i j).
Proof. unfold bdepth;rewrite choose_value;reflexivity. Qed.
Lemma evaluate_formula_size s i tag e f:value s i (fsize tag e f)=width_formula s (value s i tag) (value s i e) (value s i f).
Proof. unfold fsize,width_formula;rewrite choose_value;cbn [lit add value calculate];now rewrite !evaluate_size. Qed.
Lemma evaluate_formula_word s i tag e f j:value s i (fword tag e f j)=read_formula s (value s i tag) (value s i e) (value s i f) (value s i j).
Proof. unfold fword,read_formula;rewrite !choose_value;cbn [eq sub lt lit value calculate];rewrite !evaluate_word,!evaluate_size;
 cbn [sub lit value calculate];rewrite !evaluate_size;destruct (value s i tag=?0),(Nat.eqb_spec (value s i j) 0),((value s i j-1)<?width_word s (value s i e));reflexivity. Qed.
Definition natural_base (s:store) x t:=width_word s x=ClosedTarget.size t /\forall j,j<ClosedTarget.size t->
 read_word s x j=token_word (nth j (Intervals.prefix t) (rank_token 0)) /\read_depth s x j=snd (nth j (annotate 0 t) default_cell).
Definition natural_formula s tag x y t:=width_formula s tag x y=ClosedTarget.size t /\forall j,j<ClosedTarget.size t->
 read_formula s tag x y j=token_word (nth j (Intervals.prefix t) (rank_token 0)).
Lemma natural_holds s i e t:natural_base s (value s i e) t<->holds_base s i e t.
Proof. unfold holds_base,natural_base;rewrite evaluate_size;split;intros [Sz W];split;auto.
 - intros j k J K;rewrite evaluate_depth,evaluate_word,J;apply W,K.
 - intros j J;specialize (W (lit j) j eq_refl J);now rewrite evaluate_word,evaluate_depth in W.
Qed.
Lemma natural_extent s tag x y u v:natural_base s x u->natural_base s y v->natural_formula s tag x y (form_tree tag u v).
Proof. intros A B;destruct (formula_slot s 0 (lit tag) (lit x) (lit y) u v (proj1 (natural_holds s 0 (lit x) u) A) (proj1 (natural_holds s 0 (lit y) v) B)) as [S F];
 unfold natural_formula;rewrite evaluate_formula_size in S;split;[exact S|];intros j J;specialize (F (lit j) j eq_refl J);now rewrite evaluate_formula_word in F. Qed.
Lemma immediate_base s k:natural_base s (2*k+1) (rank k).
Proof. apply (proj2 (natural_holds s 0 (lit (2*k+1)) (rank k)));now apply immediate. Qed.
Lemma resident_base w top rows sizes s p t:memory_image w top rows sizes s->resident rows p t->s 98 p=ClosedTarget.size t->natural_base s (2*p) t.
Proof. intros M R Size;apply (proj2 (natural_holds s 0 (lit (2*p)) t));apply (region s 0 (lit (2*p)) t p eq_refl Size);
 pose proof (memory_reads w top rows sizes s p t M R) as W;intros k K;destruct (W k ltac:(rewrite annotations,annotated_size;exact K)) as [T D];split;[|exact D];rewrite T;
 rewrite <- (erase_annotations t 0),(map_read fst (annotated 0 t) default_cell (rank_token 0) k) by (rewrite annotated_size;exact K);now rewrite annotations. Qed.
