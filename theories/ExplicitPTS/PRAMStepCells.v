From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals ClosedTarget PRAMScan PRAMProgram PRAMState
 Framing RAMFrameLanes PRAMRagged PRAMPieces PRAMOpenResult PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix PRAMWords PRAMProbeLevels PRAMRangePort PRAMRetain.
Import ListNotations.

(** Marked-step rows use absolute raw tree addresses. A step at record
    [i] reads the previous raw tree at [1+parent(i)], the next at [1+i],
    and the mark from its own payload. All subtree boundaries are read
    from the operand-size column. *)
Definition opcode_step:=RAMFrameLanes.opcode (Framing.step 0).
Definition active (tree_mode:bool):=let is_step:=eq (cell 1) (lit opcode_step) in
 if tree_mode then mul is_step (mul (le (lit 2) index) (lt index (load 2 (lit 2)))) else is_step.
Definition source:=add (cell 40) (lit 1).
Definition target:=add index (lit 1).
Definition shift:=cell 3.
Definition marked:=add source shift.
Definition next p:=add p (lit 1).
Definition right p:=let left:=next p in add left (load 98 left).
Definition tail:=sub (load 98 source) (add shift (load 98 marked)).
Definition middle:=sub (load 98 target) (add shift (cell 252)).
Definition gate tree_mode:=mul (active tree_mode)
 (mul (lt (next shift) (load 98 source)) (mul (eq (load 96 marked) (lit 11))
      (mul (eq (load 96 (next marked)) (lit 7)) (le (add shift (cell 252)) (load 98 target))))).
Definition locate q tree_mode:=
 [atrow q 252 tail;atrow q 253 middle;atrow q 254 (gate tree_mode);
  atrow q 222 (right (next marked));atrow q 233 (load 98 (cell 222));
  atrow q 234 (right marked);atrow q 235 (load 98 (cell 234));
  atrow q 223 (add target shift);atrow q 217 (mul (cell 254) (cell 253))].
Definition front q:=[atrow q 260 source;atrow q 261 target;atrow q 262 shift].
Definition back q:=[atrow q 260 (add marked (load 98 marked));atrow q 261 (add (cell 223) (cell 253));atrow q 262 (cell 252)].
Definition fringes q n:=front q++query q n 255++back q++query q n 256.
Definition prepared q cap n tree_mode:=locate q tree_mode++fringes q n++
 [atrow q 235 (load 98 (cell 234))]++PRAMRagged.packing q cap++PRAMPieces.pieces cap++
 [atrow cap 230 (load 96 (add (load 223 (cell 220)) (cell 221)))].
Definition checked_steps q cap n tree_mode:=prepared q cap n tree_mode++PRAMOpenResult.open_program q cap++
 [atrow q 277 (choose (active tree_mode) (mul (cell 254) (mul (cell 255) (mul (cell 256) (cell 249)))) (lit 1))].
Record step_info:=StepInfo { previous:nat; following:nat; offset:nat; suffix:nat; gap:nat; clear:bool;
 body:nat; arg:nat }.
Definition information (tree_mode:bool) (s:store) i:=let old:=1+s 40 i in let fresh:=S i in let k:=s 3 i in let p:=old+k in
 let rest:=s 98 old-(k+s 98 p) in let span:=s 98 fresh-(k+rest) in
 let act:=(s 1 i=?opcode_step) && (if tree_mode then (2<=?i)&&(i<?s 2 2) else true) in
 StepInfo old fresh k rest span (act && (S k<?s 98 old) && (s 96 p=?11) && (s 96 (S p)=?7) && (k+rest<=?s 98 fresh))
 (S (S p)+s 98 (S (S p))) (S p+s 98 (S p)).
