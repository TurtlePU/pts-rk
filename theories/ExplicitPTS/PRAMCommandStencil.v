From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetVector PRAMProgram PRAMState PRAMScan RangeMachine PRAMSourceTape PRAMStencil.
Import ListNotations.

Fixpoint up s:=match s with constant k=>constant k|input i=>input (S i)|succ a=>succ (up a)|plus a b=>plus (up a) (up b)
 |minus a b=>minus (up a) (up b)|times a b=>times (up a) (up b)|halve a=>halve (up a)|root a=>root (up a)
 |depth a=>depth (up a)|power a=>power (up a) end.
Lemma read_up s i f:read (i::f) (up s)=read f s.
Proof. induction s;cbn [up read nth];congruence. Qed.
Definition expr e:=fixed (expr_node e).
Definition body p:=fixed (program_node p).
Definition imm a:=PRAMStencil.tagged 0 [word a].
Definition lane:=expr Lane.
Definition half a:=PRAMStencil.tagged 3 [a].
Definition load s a:=PRAMStencil.tagged 4 [fixed (port_node (side s));a].
Definition calc op a b:=PRAMStencil.tagged 5 [fixed (port_node (arithmetic_tag op));a;b].
Definition choose c a b:=PRAMStencil.tagged 6 [c;a;b].
Definition publish a b:=PRAMStencil.tagged 0 [a;b].
Definition assign r e p:=PRAMStencil.tagged 1 [fixed (port_node (register r));e;p].
Definition branch e t f:=PRAMStencil.tagged 2 [e;t;f].
Definition cmd n a b dest p:=tuple [word n;unary a;unary b;unary dest;p].
Definition one x:=pair x (fixed Nil).
Definition empty:=fixed Nil.
Lemma build_cmd n a b d p f v q:build p f v=program_node q->build (cmd n a b d p) f v=command_node (Command (read f n) (read f a) (read f b) (read f d) q).
Proof. intro P;unfold cmd;rewrite build_tuple;cbn [map build];now rewrite P. Qed.
Lemma build_join a b f v xs ys:build a f v=PRAMSourceTape.commands xs->build b f v=PRAMSourceTape.commands ys->
 build (join a b) f v=PRAMSourceTape.commands (xs++ys).
Proof. intros A B;cbn [build];rewrite A,B;unfold PRAMSourceTape.commands;now rewrite chain_concat,map_app. Qed.
Lemma build_one c f v x:build c f v=command_node x->build (one c) f v=PRAMSourceTape.commands [x].
Proof. intro C;unfold one;cbn [build];rewrite C;reflexivity. Qed.
Lemma build_pair a b f v x xs:build a f v=command_node x->build b f v=PRAMSourceTape.commands xs->
 build (pair a b) f v=PRAMSourceTape.commands (x::xs).
Proof. intros A B;cbn [build];now rewrite A,B. Qed.
Definition scan_body d:=let cell:=expr (ReadAt LeftBank Lane) in let stride:=imm d in
 publish lane (choose (calc Smaller lane stride) cell (calc Plus cell (load LeftBank (calc Minus lane stride)))).
Definition scan n bank rounds:=let b:=up bank in let next:=cmd (up n) b b b (scan_body (power (input 0))) in
 loop rounds empty (join (slot 0) (one next)).
Lemma scan_at n bank rounds f v:build (scan n bank rounds) f v=PRAMSourceTape.commands (scan_commands (read f n) (read f bank) (read f rounds)).
Proof.
 unfold scan;apply (build_loop _ _ _ _ _ (fun j=>PRAMSourceTape.commands (scan_commands (read f n) (read f bank) j)));[reflexivity|].
 intro j;apply build_join;[reflexivity|apply build_one;unfold add_round;rewrite <-(read_up n j f),<-(read_up bank j f);apply build_cmd;reflexivity].
Qed.
Definition search_more rest:=let lo:=Var LowReg in let hi:=Var HighReg in let mid:=Var MidReg in let p:=Var PivotReg in
 branch (expr (ltE lo hi)) (assign MidReg (expr (plusE lo (Half (minusE hi lo))))
 (assign PivotReg (expr (ltE (ReadAt RightBank mid) (Var KeyReg)))
 (assign LowReg (expr (Select p (plusE mid (Const 1)) lo)) (assign HighReg (expr (Select p hi mid)) rest))))
 (body (Publish Lane lo)).
Definition search rounds:=loop rounds (body (Publish Lane (Var LowReg))) (search_more (slot 0)).
Lemma search_at rounds f v:build (search rounds) f v=program_node (RangeMachine.search (read f rounds)).
Proof. unfold search;apply (build_loop _ _ _ _ _ (fun j=>program_node (RangeMachine.search j)));reflexivity. Qed.
Definition bounds q n k src sorted dst:=cmd q src sorted dst (assign KeyReg (expr (ReadAt LeftBank Lane))
 (assign LowReg (expr (Const 0)) (assign HighReg (imm n) (search k)))).
Lemma bounds_at q n k src sorted dst f v:build (bounds q n k src sorted dst) f v=
 command_node (RangeMachine.bounds (read f q) (read f n) (read f k) (read f src) (read f sorted) (read f dst)).
Proof. unfold bounds,RangeMachine.bounds;apply build_cmd.
 cbn [assign PRAMStencil.tagged imm tuple fold_right build expr];rewrite search_at;reflexivity. Qed.
Definition before s:=choose (calc Same s (expr (Const 0))) (expr (Const 0)) (load RightBank (calc Minus s (expr (Const 1)))).
Definition conjunction n src buf out:=join (one (cmd n src src buf (body (Publish Lane (eqE (ReadAt LeftBank Lane) (Const 0))))))
 (join (scan n buf (depth n)) (one (cmd (constant 1) buf buf out (publish lane (calc Same (before (imm n)) (expr (Const 0))))))).
Lemma conjunction_at n src buf out f v:build (conjunction n src buf out) f v=
 PRAMSourceTape.commands (PRAMState.conjunction (read f n) (read f src) (read f buf) (read f out)).
Proof. unfold conjunction,PRAMState.conjunction;apply build_join;[apply build_one;apply build_cmd;reflexivity|apply build_join];
 [exact (scan_at n buf (depth n) f v)|apply build_one;apply (build_cmd (constant 1) buf buf out);reflexivity]. Qed.
