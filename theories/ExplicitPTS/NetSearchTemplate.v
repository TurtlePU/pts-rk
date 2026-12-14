From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetAdd NetControl NetCircuit NetCost NetEnv NetVector NetProgram NetStage NetStore NetTemplate NetNumerals PRAMProgram RangeMachine.
Import ListNotations.

(** A one-hole first-order program. Compiling it leaves one occurrence
    of the continuation wire, so wrapping a new binary-search iteration
    never copies or disposes of a previously constructed program. *)
Inductive frame:=Hole|BindFrame (r:reg)(value:expr)(tail:frame)
 | Yes(test:expr)(yes:frame)(no:program)|No(test:expr)(yes:program)(no:frame).
Fixpoint insert f p:=match f with Hole=>p|BindFrame r e t=>Assign r e(insert t p)
 |Yes c y n=>Branch c(insert y p)n|No c y n=>Branch c y(insert n p)end.
Fixpoint encoded w f p:=match f with Hole=>p
 |BindFrame r e t=>Seq(fan(Op Identity)(NetVector.compile w e))(Seq(rebuild r)(encoded w t p))
 |Yes c y n=>choose_code(NetVector.compile w c)(encoded w y p)(compile_program w n)
 |No c y n=>choose_code(NetVector.compile w c)(compile_program w y)(encoded w n p) end.
Lemma encoded_correct w f p:encoded w f(compile_program w p)=compile_program w(insert f p).
Proof. induction f;cbn [encoded insert compile_program];congruence. Qed.
Lemma expression_same w e:NetVector.compile 0 e=NetVector.compile w e.
Proof. induction e;cbn [NetVector.compile];congruence. Qed.
Lemma program_same w p:compile_program 0 p=compile_program w p.
Proof. induction p;cbn [compile_program];repeat rewrite (expression_same w);rewrite ?IHp,?IHp1,?IHp2;reflexivity. Qed.
Definition default_answer:=Publish Lane(Var LowReg).
Definition search_layer:=Yes (ltE (Var LowReg)(Var HighReg))
 (BindFrame MidReg (plusE(Var LowReg)(Half(minusE(Var HighReg)(Var LowReg))))
  (BindFrame PivotReg (ltE(ReadAt RightBank(Var MidReg))(Var KeyReg))
  (BindFrame LowReg (Select(Var PivotReg)(plusE(Var MidReg)(Const 1))(Var LowReg))
  (BindFrame HighReg (Select(Var PivotReg)(Var HighReg)(Var MidReg)) Hole))))default_answer.
Lemma add_layer k:insert search_layer(search k)=search(S k). Proof. reflexivity. Qed.
Definition literal_site:=Seq(project 4).
Definition assignment r value tail:=Seq(fan(Op Identity)value)(Seq(rebuild r)tail).
Definition bound_header ncode tail:=assignment KeyReg(NetVector.compile 0(ReadAt LeftBank Lane))
 (assignment LowReg(NetVector.compile 0(Const 0))(assignment HighReg(literal_site ncode)tail)).
Definition live_test qcode:=Seq(zip_code (project 4)(literal_site qcode))(Op(MapOp(Arithmetic Smaller))).
Definition outside:=compile_program 0(Publish Lane(Const 0)).
Definition bounds_shell ports key sorted dest qcode ncode tail:=
 Seq(fan(Op Identity)(Seq(load(bounds 0 0 0 key sorted dest))
   (Seq initialize_code(Seq(choose_code(live_test qcode)(bound_header ncode tail) outside)(Op Write)))))
   (store_code ports dest).
Lemma shell_value ports key sorted dest q n k w:
 bounds_shell ports key sorted dest(Op(BroadcastWord(numeral q)))(Op(BroadcastWord(numeral n)))(compile_program 0(search k))=
 command_code ports w(bounds q n k key sorted dest).
Proof. unfold bounds_shell,bound_header,live_test,assignment,literal_site,outside,command_code,run_stage,stage_code,bounds,padded,load;
 cbn [PRAMState.width PRAMState.lane_program PRAMState.left_port PRAMState.right_port PRAMState.destination compile_program NetVector.compile];
 rewrite (program_same w (search k));reflexivity. Qed.
Definition emit_literal word:=(Reading word [] Stop).
Inductive generator:=Start(q n clock:tree)|QCode(n clock:tree)(a:assembler)|NCode(q:code)(clock:tree)(a:assembler)
 |Rounds(q n:code)(clock:tree)(tail:code)|Finished(p:code).
Definition react ports key sorted dest s:generator*nat:=match s with
 |Start q n clock=>(QCode n clock(emit_literal q),1)
 |QCode n clock(Ready q Stop)=>(NCode q clock(emit_literal n),1)
 |QCode n clock a=>let '(b,v):=NetTemplate.step a in(QCode n clock b,v)
 |NCode q clock(Ready n Stop)=>(Rounds q n clock(compile_program 0 default_answer),1)
 |NCode q clock a=>let '(b,v):=NetTemplate.step a in(NCode q clock b,v)
 |Rounds q n (NetWords.Bit _ clock)p=>(Rounds q n clock(encoded 0 search_layer p),1)
 |Rounds q n Nil p=>(Finished(bounds_shell ports key sorted dest q n p),1)
 |_ =>(s,0)end.
Inductive runs ports key sorted dest :generator->nat->generator->Prop:=idle g:runs ports key sorted dest g 0 g
 |tick a b n c:react ports key sorted dest a=(b,1)->runs ports key sorted dest b n c->runs ports key sorted dest a(S n)c.
Lemma through P K A D a n b:runs P K A D a n b->forall m c,runs P K A D b m c->runs P K A D a(n+m)c.
Proof. induction 1 as [g|a t n c R T IH];intros m z Next;cbn;[exact Next|eapply tick;[exact R|apply IH;exact Next]]. Qed.
Inductive side:=FirstLiteral(n clock:tree)|NextLiteral(q:code)(clock:tree).
Definition working s a:=match s with FirstLiteral n clock=>QCode n clock a|NextLiteral q clock=>NCode q clock a end.
Definition next s word:=match s with FirstLiteral n clock=>NCode word clock(emit_literal n)|NextLiteral q clock=>Rounds q word clock(compile_program 0 default_answer) end.
Lemma restore P K A D s xs:forall acc,runs P K A D(working s(Restoring xs acc Stop))(length xs+2)(next s(Op(BroadcastWord(rev xs++acc)))).
Proof. induction xs;intros acc;[destruct s;do 2(eapply tick;[reflexivity|]);constructor|].
 cbn [rev length];rewrite <-app_assoc;cbn [app];eapply tick;[|apply IHxs];destruct s;reflexivity. Qed.
Lemma take_word P K A D s xs:forall acc,runs P K A D(working s(Reading(stream xs) acc Stop))(S(length xs))(working s(Restoring(rev xs++acc)[] Stop)).
Proof. induction xs;intros acc;[destruct s;eapply tick;[reflexivity|constructor|reflexivity|constructor]|].
 cbn [rev length];rewrite <-app_assoc;cbn [app];eapply tick;[|apply IHxs];destruct s;reflexivity. Qed.
Lemma word_ready P K A D s xs:runs P K A D(working s(emit_literal(stream xs)))(2*length xs+3)(next s(Op(BroadcastWord xs))).
Proof. pose proof(take_word P K A D s xs [])as T;rewrite app_nil_r in T.
 pose proof(restore P K A D s(rev xs)[])as R;rewrite app_nil_r,rev_involutive,length_rev in R.
 replace(2*length xs+3)with(S(length xs)+(length xs+2))by lia;eapply through;eassumption. Qed.
Lemma body_ready P K A D q n clock:forall k,runs P K A D(Rounds q n(stream clock)(compile_program 0(search k)))(S(length clock))
 (Finished(bounds_shell P K A D q n(compile_program 0(search(k+length clock))))).
Proof. induction clock as [|b clock IH];intro k;[rewrite Nat.add_0_r;eapply tick;[reflexivity|constructor]|].
 cbn [length];replace(k+S(length clock))with(S k+length clock)by lia;eapply tick;[reflexivity|rewrite encoded_correct,add_layer;apply IH]. Qed.
Theorem generate_search P K A D q n clock w:
 runs P K A D(Start(stream(numeral q))(stream(numeral n))(stream clock))
 (2*(length(numeral q)+length(numeral n))+length clock+8)(Finished(command_code P w(bounds q n(length clock)K A D))).
Proof. pose proof(word_ready P K A D (FirstLiteral(stream(numeral n))(stream clock))(numeral q))as Q.
 pose proof(word_ready P K A D (NextLiteral(Op(BroadcastWord(numeral q)))(stream clock))(numeral n))as N.
 pose proof(body_ready P K A D (Op(BroadcastWord(numeral q)))(Op(BroadcastWord(numeral n)))clock 0)as T;cbn [Nat.add] in T;rewrite (shell_value _ _ _ _ _ _ _ w) in T.
 replace (2*(length(numeral q)+length(numeral n))+length clock+8)with(S((2*length(numeral q)+3)+((2*length(numeral n)+3)+S(length clock))))by lia.
 eapply tick;[reflexivity|eapply through;[exact Q|eapply through;[exact N|exact T]]]. Qed.
