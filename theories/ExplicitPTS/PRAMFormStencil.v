From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetVector PRAMProgram PRAMState PRAMScan PRAMExpressions PRAMColumns PRAMMatrix
 PRAMSourceTape PRAMStencil PRAMCommandStencil.
Import ListNotations.

Inductive formula:=lit (n:scalar)|index|load (p:scalar) (address:formula)|half (a:formula)|bin (op:arithmetic) (a b:formula)
 |shift (h:scalar) (a:formula).
Fixpoint denote f e:=match e with lit n=>literal (read f n)|index=>PRAMExpressions.index|load p a=>PRAMExpressions.load (read f p) (denote f a)
 |half a=>PRAMExpressions.half (denote f a)|bin op a b=>binary op (denote f a) (denote f b)|shift h a=>PRAMMatrix.shift (read f h) (denote f a) end.
Definition map2 n a b d term:=one (cmd n a b d (publish lane term)).
Definition push_halves h n d:=let w:=up n in let r:=up d in
 loop h empty (join (slot 0) (map2 w r r r (expr (Half L)))).
Fixpoint code e n d:=match e with
 |lit x=>map2 n d d d (imm x)|index=>map2 n d d d lane
 |load p a=>join (code a n d) (map2 n d p d (expr (ReadAt RightBank L)))
 |half a=>join (code a n d) (map2 n d d d (expr (Half L)))
 |bin op a b=>join (code a n d) (join (code b n (succ d)) (map2 n d (succ d) d (expr (Calc op L R))))
 |shift h a=>join (code a n d) (push_halves h n d) end.
Definition placed n p e scratch:=join (code e n scratch) (map2 n scratch scratch p (expr L)).
Lemma map2_at n a b d t f v e:build t f v=expr_node e->build (map2 n a b d t) f v=
 PRAMSourceTape.commands [PRAMExpressions.map2 (read f n) (read f a) (read f b) (read f d) e].
Proof. intro T;apply build_one,build_cmd;unfold publish,PRAMStencil.tagged;cbn [tuple fold_right build lane expr];now rewrite T. Qed.
Fixpoint halves h n d:=match h with 0=>[]|S k=>halves k n d++[PRAMExpressions.map2 n d d d (Half L)] end.
Lemma halve_loop h n d f v:build (push_halves h n d) f v=PRAMSourceTape.commands (halves (read f h) (read f n) (read f d)).
Proof. unfold push_halves;apply (build_loop _ _ _ _ _ (fun j=>PRAMSourceTape.commands (halves j (read f n) (read f d))));[reflexivity|].
 intro j;apply build_join;[reflexivity|rewrite <-(read_up n j f),<-(read_up d j f);apply map2_at;reflexivity]. Qed.
Lemma compile_shift k e n d:compile n d (PRAMMatrix.shift k e)=compile n d e++halves k n d.
Proof. induction k;[cbn [halves PRAMMatrix.shift];now rewrite app_nil_r|cbn [PRAMMatrix.shift compile halves];now rewrite IHk,app_assoc]. Qed.
Theorem code_at e n d f v:build (code e n d) f v=PRAMSourceTape.commands (compile (read f n) (read f d) (denote f e)).
Proof.
 revert d;induction e;intros d;cbn [code denote compile].
 - apply map2_at;reflexivity.
 - apply map2_at;reflexivity.
 - apply build_join;[apply IHe|apply map2_at;reflexivity].
 - apply build_join;[apply IHe|apply map2_at;reflexivity].
 - apply build_join;[apply IHe1|apply build_join;[exact (IHe2 (succ d))|apply (map2_at n d (succ d) d);reflexivity]].
 - rewrite compile_shift;apply build_join;[apply IHe|apply halve_loop].
Qed.
Theorem placed_at n p e scratch f v:build (placed n p e scratch) f v=
 PRAMSourceTape.commands (PRAMColumns.code (read f scratch) (Put (read f n) (read f p) (denote f e))).
Proof. unfold placed,PRAMColumns.code;cbn [count port PRAMColumns.formula];apply build_join;[apply code_at|apply map2_at;reflexivity]. Qed.
Fixpoint plain e:=match e with literal x=>lit (constant x)|PRAMExpressions.index=>index|PRAMExpressions.load p a=>load (constant p) (plain a)
 |PRAMExpressions.half a=>half (plain a)|binary op a b=>bin op (plain a) (plain b) end.
Lemma plain_value f e:denote f (plain e)=e.
Proof. induction e;cbn [plain denote read];congruence. Qed.
Definition choose c x y:=let zero:=bin Same c (lit (constant 0)) in
 bin Plus (bin Times (bin Same zero (lit (constant 0))) x) (bin Times zero y).
