From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals ClosedTarget Streaming PRAMScan PRAMProgram PRAMState
 PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix PRAMWords PRAMWordViews PRAMPieces PRAMRagged
 PRAMOpenOwners PRAMOpenEmit PRAMOpenResult PRAMDescriptors PRAMRetain.
Import ListNotations.

(** Ordinary-target comparisons allocate workers only for weak and beta
    views. All other source shapes use the constant number of physical
    interval queries. A weakening acts like a one-hole substitution. *)
Definition target_length:=fsize (cell 324) (cell 325) (cell 326).
Definition needs_open:=mul (has_tag 320 3) (add (has_tag 321 3) (has_tag 321 4)).
Definition prepare_rows q:=
 [atrow q 217 (mul needs_open target_length);
  atrow q 222 (half (cell 322));
  atrow q 233 (choose (has_tag 321 3) (lit 1) (bsize (cell 322)));
  atrow q 234 (half (choose (has_tag 321 3) (cell 322) (cell 323)));
  atrow q 235 (bsize (choose (has_tag 321 3) (cell 322) (cell 323)))].
Definition weak_at:=eq (load 321 (cell 220)) (lit 3).
Definition expected_at:=let row:=cell 220 in fword (load 324 row) (load 325 row) (load 326 row) (cell 221).
Definition prepare_slots cap:=
 [atrow cap 228 (choose weak_at (lit 0) (cell 228));atrow cap 227 (choose weak_at (load 323 (cell 220)) (cell 227));
  atrow cap 230 expected_at].
Definition after_emit cap:=let operand:=load 322 (cell 220) in let j:=cell 221 in
 [atrow cap 250 (choose weak_at (bword operand j) (lit 0));atrow cap 251 (choose weak_at (bdepth operand j) (lit 0));
  atrow cap 247 (choose weak_at (lifted_word (cell 250) (cell 251) (load 323 (cell 220))) (cell 247))].
Definition ordinary q cap:=prepare_rows q++packing q cap++pieces cap++prepare_slots cap++
 owner_steps cap++emission cap++after_emit cap++result q cap++[atrow q 276 (cell 249)].
Lemma ordinary_width q s j:j<q->let z:=semantics (prepare_rows q) s in z 217 j=
 if (s 320 j=?3)&&((s 321 j=?3)||(s 321 j=?4)) then value s j target_length else 0.
Proof. intros J z;unfold z,prepare_rows;cbn [semantics];rewrite !at_other,at_self by lia;unfold needs_open;cbn [add mul has_tag eq cell lit value calculate];
 destruct (s 320 j=?3),(Nat.eqb_spec (s 321 j) 3),(Nat.eqb_spec (s 321 j) 4);cbn;lia.
Qed.
