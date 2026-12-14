From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetVector PRAMProgram PRAMState.
Import ListNotations.

(** The physical source tape uses lists of fields. Bank indices are unary;
    stage widths and lane-program literals are least-significant-bit first. *)
Fixpoint port_node n:=match n with 0=>Nil|S k=>NetWords.Bit false (port_node k) end.
Definition nat_word n:=stream (numeral n).
Definition tagged k xs:=Cell (port_node k) (chain xs).
Definition side s:=match s with LeftBank=>0|RightBank=>1 end.
Definition register r:=match r with LowReg=>0|HighReg=>1|MidReg=>2|KeyReg=>3|PivotReg=>4 end.
Definition arithmetic_tag op:=match op with Plus=>0|Minus=>1|Times=>2|Smaller=>3|Same=>4|PRAMProgram.Bit=>5 end.
Fixpoint expr_node e:=match e with
 |Const x=>tagged 0 [nat_word x]|Lane=>tagged 1 []|Var r=>tagged 2 [port_node (register r)]
 |Half a=>tagged 3 [expr_node a]|ReadAt s a=>tagged 4 [port_node (side s);expr_node a]
 |Calc op a b=>tagged 5 [port_node (arithmetic_tag op);expr_node a;expr_node b]
 |Select c a b=>tagged 6 [expr_node c;expr_node a;expr_node b] end.
Fixpoint program_node p:=match p with Publish a b=>tagged 0 [expr_node a;expr_node b]
 |Assign r e t=>tagged 1 [port_node (register r);expr_node e;program_node t]
 |Branch e t f=>tagged 2 [expr_node e;program_node t;program_node f] end.
Definition command_node c:=chain [nat_word (width c);port_node (left_port c);port_node (right_port c);
 port_node (destination c);program_node (lane_program c)].
Definition commands cs:=chain (map command_node cs).
