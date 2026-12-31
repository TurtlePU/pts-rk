From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetControl NetCircuit NetCost NetEnv NetVector NetProgram NetStage NetStore NetTemplate NetPrecision.
From PTSrk.ExplicitPTS Require Import PRAMProgram PRAMState.
Import ListNotations.

Definition serial:=Link SerialLink.
Definition parallel:=Link ParallelLink.
Definition dup l r := serial (Fixed(Op Copy))(parallel l r).
Definition packed_zip l r:=serial(dup l r)(Fixed(Op PairLanes)).
Definition masked c l r :=serial(packed_zip c (packed_zip l r))(Fixed(Op(MapOp SelectValue))).
Fixpoint rename_expr (f:nat->nat) e:=match e with Const n=>Const(f n)|Lane=>Lane|Var r=>Var r|Half a=>Half(rename_expr f a)
  |ReadAt s a=>ReadAt s(rename_expr f a)|Calc op a b=>Calc op(rename_expr f a)(rename_expr f b)
  |Select c a b=>Select(rename_expr f c)(rename_expr f a)(rename_expr f b) end.
Fixpoint rename_program f p :=match p with Publish a b=>Publish(rename_expr f a)(rename_expr f b)
  |Assign r e p=>Assign r(rename_expr f e)(rename_program f p)|Branch c a b=>Branch(rename_expr f c)(rename_program f a)(rename_program f b) end.
Definition rename_command f c:=Command(f(PRAMState.width c))(left_port c)(right_port c)(PRAMState.destination c)(rename_program f(lane_program c)).
Fixpoint symbolic_expr (imm:nat->stencil) e:=match e with Const n=>serial(Fixed(project 4))(imm n)
  |Lane=>Fixed(project 4)|Var r=>Fixed(project(register_slot r))|Half a=>serial(symbolic_expr imm a)(Fixed(Op(MapOp Halve)))
  |ReadAt src a=>serial(dup(Fixed(project(memory_slot src)))(dup(symbolic_expr imm a)(Fixed(project(2+memory_slot src))))) (Fixed(Seq(Op Fetch)(Op(MapOp Normalize))))
  |Calc op a b=>serial(packed_zip(symbolic_expr imm a)(symbolic_expr imm b))(Fixed(Op(MapOp(Arithmetic op))))
  |Select c a b=>masked(symbolic_expr imm c)(symbolic_expr imm a)(symbolic_expr imm b) end.
Fixpoint symbolic_program imm p :=match p with Publish a b=>packed_zip(symbolic_expr imm a)(symbolic_expr imm b)
  |Assign r e p=>serial(dup(Fixed(Op Identity))(symbolic_expr imm e))(serial(Fixed(rebuild r))(symbolic_program imm p))
  |Branch c a b=>masked(symbolic_expr imm c)(symbolic_program imm a)(symbolic_program imm b) end.
Definition symbolic_command ports imm c:=serial
  (dup(Fixed(Op Identity))(serial(Fixed(load c))(serial(Fixed initialize_code)
    (serial(symbolic_program imm(padded(PRAMState.width c)(lane_program c)))(Fixed(Op Write))))))
  (Fixed(store_code ports(PRAMState.destination c))).
Lemma symbolic_expr_value imm f args w e:(forall n,expand(imm n)args=Op(BroadcastWord(numeral(f n)))) ->
  expand(symbolic_expr imm e)args=NetVector.compile w(rename_expr f e).
Proof. intro I;induction e;cbn [symbolic_expr rename_expr NetVector.compile serial expand connect_link dup parallel packed_zip masked];rewrite ?I,?IHe,?IHe1,?IHe2,?IHe3;reflexivity. Qed.
Lemma symbolic_program_value imm f args w p:(forall n,expand(imm n)args=Op(BroadcastWord(numeral(f n)))) ->
  expand(symbolic_program imm p)args=compile_program w(rename_program f p).
Proof. intro I;induction p;cbn [symbolic_program rename_program compile_program serial expand connect_link dup parallel packed_zip masked];rewrite ?(symbolic_expr_value _ _ _ w _ I),?IHp,?IHp1,?IHp2;reflexivity. Qed.
Lemma symbolic_command_value ports imm f args w c : f 0=0->(forall n,expand(imm n)args=Op(BroadcastWord(numeral(f n)))) ->
  expand(symbolic_command ports imm c)args=command_code ports w(rename_command f c).
Proof. intros Z I;unfold symbolic_command,command_code,run_stage,stage_code;cbn [serial expand connect_link dup parallel];rewrite (symbolic_program_value _ _ _ w _ I).
  unfold padded;cbn [rename_program rename_expr];rewrite Z;reflexivity. Qed.
Lemma symbolic_expr_proper imm k e:(forall n,proper(imm n)k)->proper(symbolic_expr imm e)k.
Proof. intros I;induction e;cbn [symbolic_expr serial proper dup parallel packed_zip masked];intuition. Qed.
Lemma symbolic_program_proper imm k p:(forall n,proper(imm n)k)->proper(symbolic_program imm p)k.
Proof. intros I;induction p;cbn [symbolic_program serial proper dup parallel packed_zip masked];intuition auto using symbolic_expr_proper. Qed.
Lemma symbolic_command_proper ports imm k c:(forall n,proper(imm n)k)->proper(symbolic_command ports imm c)k.
Proof. intros I;unfold symbolic_command;cbn [serial proper dup parallel];intuition auto using symbolic_program_proper. Qed.

Lemma rename_id_expr f e :(forall i,i<=NetPrecision.literals e->f i=i)->rename_expr f e=e.
Proof. induction e;intro I;cbn [rename_expr NetPrecision.literals] in *;f_equal;first [reflexivity|apply I;lia|apply IHe;intros;apply I;lia|apply IHe1;intros;apply I;lia|apply IHe2;intros;apply I;lia|apply IHe3;intros;apply I;lia]. Qed.
Lemma rename_id_prog f p :(forall i,i<=NetPrecision.constants p->f i=i)->rename_program f p=p.
Proof. induction p;intro I;cbn [rename_program NetPrecision.constants] in *;f_equal;first [reflexivity|apply rename_id_expr;intros;apply I;lia|apply IHp;intros;apply I;lia|apply IHp1;intros;apply I;lia|apply IHp2;intros;apply I;lia]. Qed.
