From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals ClosedTarget PRAMScan PRAMProgram PRAMState
 PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix PRAMWords PRAMWordViews PRAMPieces PRAMHeads PRAMProbeLevels PRAMAtomic.
Import ListNotations.

(** Request descriptor columns 320--327 are the output of the physical
    decoder. Source tags are missing, plain, virtual product, weakened,
    applied and component rank, numbered from zero in that order. *)
Definition scalar_at x:=bword x (lit 0).
Definition has_tag p k:=eq (cell p) (lit k).
Definition present x:=eq (eq x (lit 0)) (lit 0).
Definition rank_of_word x:=let rank:=payload x in mul (eq x (mul (lit 4) rank)) (add rank (lit 1)).
Definition rank_head:=let x:=scalar_at (cell 322) in let y:=scalar_at (cell 323) in
 choose (has_tag 321 0) (lit 0) (choose (has_tag 321 2) (lit 0)
 (choose (has_tag 321 5) (load 207 (cell 322)) (choose (has_tag 321 4)
      (rank_of_word (choose (eq x (lit 2)) y x)) (rank_of_word x)))).
Definition left_child x:=mul (lit 2) (add (half x) (lit 1)).
Definition right_child x:=let l:=add (half x) (lit 1) in mul (lit 2) (add l (load 98 l)).
Definition setup q:=
 [atrow q 274 rank_head;
  atrow q 269 (choose (has_tag 321 5) (add (mul (lit 2) (sub (cell 274) (lit 1))) (lit 1)) (cell 322));
  atrow q 270 (add (has_tag 321 2) (cell 324));
  atrow q 267 (mul (present (cell 321))
    (mul (choose (has_tag 321 5) (present (cell 274)) (lit 1))
     (choose (cell 270)
      (mul (choose (has_tag 321 2) (lit 1) (eq (scalar_at (cell 269)) (lit 3)))
           (choose (cell 324) (lit 1) (eq (scalar_at (cell 325)) (lit 3)))) (lit 1))))].
Definition left_inputs q:=let base:=cell 269 in let target:=cell 325 in
 [atrow q 265 (choose (cell 270) (choose (has_tag 321 2) base (left_child base)) base);
  atrow q 266 (choose (cell 270) (choose (cell 324) target (left_child target)) target)].
Definition right_inputs q:=
 [atrow q 265 (choose (has_tag 321 2) (cell 323) (right_child (cell 269)));
  atrow q 266 (choose (cell 324) (cell 326) (right_child (cell 325)))].
Definition simple_requests q n:=setup q++left_inputs q++atomic q n 271++right_inputs q++atomic q n 272++
 [atrow q 273 (mul (cell 267) (mul (cell 271) (choose (cell 270) (cell 272) (lit 1))))].
Lemma rank_payload s i x t:value s i x=PRAMNames.token_word (root_token t)->
 value s i (rank_of_word x)=encoded (CompactViews.is_rank t).
Proof.
 intros E;unfold rank_of_word;cbn [mul eq add lit payload value calculate];rewrite E;
 destruct t as [r|j|k|o a b];cbn [root_token PRAMNames.token_word CompactViews.is_rank encoded].
 - pose proof (PRAMScopePorts.quotient_word r 0 ltac:(lia));rewrite Nat.add_0_r in H;rewrite H,Nat.eqb_refl;cbn;lia.
 - rewrite PRAMScopePorts.quotient_word by lia;rewrite (proj2 (Nat.eqb_neq (4*j+1) (4*j)) ltac:(lia));reflexivity.
 - rewrite PRAMScopePorts.quotient_word by lia;rewrite (proj2 (Nat.eqb_neq (4*k+2) (4*k)) ltac:(lia));reflexivity.
 - destruct o;reflexivity.
Qed.
