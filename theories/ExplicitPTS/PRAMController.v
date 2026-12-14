From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMState MachineRun PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix
 PRAMProbeLevels PRAMWords PRAMRangePort PRAMDescriptors PRAMOrdinary PRAMStepCells PRAMRectangle PRAMCache.
Import ListNotations.

(** Non-nested borrowed applications each contribute just their physical
    application-body width. The nested jobs reuse the saved compact cache.
    Endpoint comparisons use the same materialized name table. *)
Definition fresh_jobs q:=let active:=mul (has_tag 320 4) (has_tag 321 4) in
 [atrow q 222 (half (cell 322));atrow q 223 (half (cell 325));atrow q 224 (bsize (cell 325));
  atrow q 217 (mul active (mul (le (bsize (cell 322)) (cell 224)) (bsize (cell 322))))].
Definition candidate_fields q:=let nested:=has_tag 320 5 in let address:=load 284 (cell 327) in let hit:=sub address (lit 1) in
 [atrow q 288 (mul (le (bsize (cell 322)) (bsize (cell 325))) (choose nested (mul (present address) (load 285 hit)) (cell 242)));
  atrow q 289 (choose nested (load 286 hit) (cell 234));atrow q 290 (choose nested (load 287 hit) (cell 235))].
Definition apply_jobs q n:=candidate_fields q++
 [atrow q 260 (half (cell 323));atrow q 261 (cell 289);atrow q 262 (cell 290)]++query q n 275++
 [atrow q 275 (choose (has_tag 288 1) (lit 1) (mul (has_tag 288 2) (mul (eq (bsize (cell 323)) (cell 290)) (cell 275))))].
Definition last_term trail:=add (load 40 (sub (load 2 trail) (lit 1))) (lit 1).
Definition endpoints q n:=
 [atrow q 260 (last_term (cell 322));atrow q 261 (last_term (cell 323));atrow q 262 (load 98 (cell 260))]++
 query q n 278++[atrow q 278 (mul (cell 278) (eq (cell 262) (load 98 (cell 261))))].
Definition record_flag:=choose (has_tag 320 0) (lit 1) (choose (has_tag 320 1) (lit 0)
 (choose (has_tag 320 2) (present (cell 274)) (choose (has_tag 320 6) (cell 278)
  (choose (has_tag 320 3) (choose (add (has_tag 321 3) (has_tag 321 4)) (cell 276) (cell 273))
   (choose (has_tag 321 4) (cell 275) (cell 273)))))).
Definition schedule (tree_mode:bool) n q arena_n cap fresh_cap step_cap:=let h:=S (Nat.sqrt n) in
 (if tree_mode then [] else table_program n h (3*(n+1)*h) arena_n)++
 fresh_jobs q++compare_rows q fresh_cap arena_n++apply_jobs q arena_n++simple_requests q arena_n++
 ordinary q cap++endpoints q arena_n++[atrow q 279 record_flag]++
 checked_steps n step_cap arena_n tree_mode.
Definition execute tree_mode n q arena_n cap fresh_cap step_cap:=
 command_list 340 (schedule tree_mode n q arena_n cap fresh_cap step_cap)++
 conjunction q 279 330 331++conjunction n 277 330 332++
 command_list 340 [atrow 1 333 (mul (load 331 (lit 0)) (load 332 (lit 0)))].
