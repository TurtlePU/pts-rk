From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetControl NetCircuit NetEnv NetVector NetProgram NetSearchTemplate NetSourceProgram PRAMProgram PRAMSourceTape PRAMPatternRules PRAMCodePattern.
Import ListNotations.
Definition cat t:=match t with Expression=>0|Program=>1 end.
Definition unary u:=match u with DoHalf=>0|DoRead s=>1+side s end.
Definition bin o:=match o with Operator op=>arithmetic_tag op|PublishPair=>6|Binding r=>7+register r end.
Definition ctx_unary u k:=packed(1+unary u)[k].
Definition ctx_next o t b k:=packed(4+cat t+2*bin o)[b;k].
Definition ctx_finish o a k:=packed(28+bin o)[a;k].
Definition ctx_first t a b k:=packed(40+cat t)[a;b;k].
Definition ctx_second t c b k:=packed(42+cat t)[c;b;k].
Definition ctx_third c a k:=packed 44[c;a;k].
Fixpoint stack (k:context):=match k with End=>Nil|Unary o k=>ctx_unary o(stack k)|Next o t b k=>ctx_next o t b(stack k)
 |Finish o a k=>ctx_finish o(encode a)(stack k)|First t a b k=>ctx_first t a b(stack k)
 |Second t c b k=>ctx_second t(encode c)b(stack k)|Third c a k=>ctx_third(encode c)(encode a)(stack k)end.
Definition parsing t x k:=packed(cat t)[x;k].
Definition literal x acc k:=packed 2[x;acc;k].
Definition rewind x out k:=packed 3[x;out;k].
Definition returned p k:=packed 4[p;k].
Definition picture s:=match s with Parse t x k=>parsing t x(stack k)|Literal x acc k=>literal x(stream acc)(stack k)
 |Rewind a b k=>rewind(stream a)(stream b)(stack k)|Done p k=>returned(encode p)(stack k)end.
Definition single_code o a:=match o with DoHalf=>Cell a(encode(Op(MapOp Halve)))|DoRead s=>
 Cell(fan_node(encode(project(memory_slot s)))(fan_node a(encode(project(2+memory_slot s)))))
 (encode(Seq(Op Fetch)(Op(MapOp Normalize))))end.
Definition zip a b:=Cell(fan_node a b)(encode(Op PairLanes)).
Definition paired_code o a b:=match o with Operator k=>Cell(zip a b)(encode(Op(MapOp(Arithmetic k))))|PublishPair=>zip a b
 |Binding r=>Cell(fan_node(encode(Op Identity))a)(Cell(encode(rebuild r))b)end.
Definition choose_code_node c a b:=Cell(zip c(zip a b))(encode(Op(MapOp SelectValue))).
Definition literal_node w:=Cell(encode(project 4))(atom 5[w]).
Lemma single_image o a:single_code o(encode a)=encode(single o a).
Proof. destruct o;reflexivity. Qed.
Lemma paired_image o a b:paired_code o(encode a)(encode b)=encode(paired o a b).
Proof. destruct o;reflexivity. Qed.
Inductive site:=parse_const|parse_lane|parse_variable(r:reg)|parse_half|parse_read(s:source)|parse_op(o:arithmetic)|parse_select
 |parse_publish|parse_assign(r:reg)|parse_branch|advance_bit(b:bool)|finish_bits|rewind_bit(b:bool)|finish_literal
 |apply_unary(u:unary_op)|push_next(o:two_op)(t:category)|apply_binary(o:two_op)|push_first(t:category)|push_second(t:category)|apply_choice.
Definition pattern id:patch:=let a:=Wire 0 in let b:=Wire 1 in let c:=Wire 2 in let k:=Wire 3 in
 match id with
 |parse_const=>(parsing Expression(packed 0[a])b,literal a Nil b)
 |parse_lane=>(parsing Expression(packed 1[])a,returned(encode(project 4))a)
 |parse_variable r=>(parsing Expression(packed 2[port_node(register r)])a,returned(encode(project(register_slot r)))a)
 |parse_half=>(parsing Expression(packed 3[a])b,parsing Expression a(ctx_unary DoHalf b))
 |parse_read s=>(parsing Expression(packed 4[port_node(side s);a])b,parsing Expression a(ctx_unary(DoRead s)b))
 |parse_op op=>(parsing Expression(packed 5[port_node(arithmetic_tag op);a;b])c,parsing Expression a(ctx_next(Operator op)Expression b c))
 |parse_select=>(parsing Expression(packed 6[a;b;c])k,parsing Expression a(ctx_first Expression b c k))
 |parse_publish=>(parsing Program(packed 0[a;b])c,parsing Expression a(ctx_next PublishPair Expression b c))
 |parse_assign r=>(parsing Program(packed 1[port_node(register r);a;b])c,parsing Expression a(ctx_next(Binding r)Program b c))
 |parse_branch=>(parsing Program(packed 2[a;b;c])k,parsing Expression a(ctx_first Program b c k))
 |advance_bit v=>(literal(NetWords.Bit v a)b c,literal a(NetWords.Bit v b)c)
 |finish_bits=>(literal Nil a b,rewind a Nil b)|rewind_bit v=>(rewind(NetWords.Bit v a)b c,rewind a(NetWords.Bit v b)c)
 |finish_literal=>(rewind Nil a b,returned(literal_node a)b)
 |apply_unary o=>(returned a(ctx_unary o b),returned(single_code o a)b)
 |push_next o t=>(returned a(ctx_next o t b c),parsing t b(ctx_finish o a c))
 |apply_binary o=>(returned b(ctx_finish o a c),returned(paired_code o a b)c)
 |push_first t=>(returned a(ctx_first t b c k),parsing t b(ctx_second t a c k))
 |push_second t=>(returned b(ctx_second t a c k),parsing t c(ctx_third a b k))
 |apply_choice=>(returned c(ctx_third a b k),returned(choose_code_node a b c)k)end.
Definition located x y:=exists i,realizes(pattern i)(picture x)(picture y).
Ltac localize id env:=exists id;exists env;split;reflexivity.
Lemma constant_step w k:located(Literal(stream w)[]k)(NetSourceProgram.step(Literal(stream w)[]k)).
Proof. destruct w;[localize finish_bits [Nil;stack k]|localize(advance_bit b)[stream w;Nil;stack k]]. Qed.
Lemma expression_case e k:located(Parse Expression(expr_node e)k)(NetSourceProgram.step(Parse Expression(expr_node e)k)).
Proof. destruct e as [n| |r|e|s e|o a b|c a b].
 - localize parse_const[nat_word n;stack k].
 - localize parse_lane[stack k].
 - destruct r;match goal with |-located(Parse _ (expr_node(Var ?r))_)_=>localize(parse_variable r)[stack k]end.
 - localize parse_half[expr_node e;stack k].
 - destruct s;match goal with |-located(Parse _ (expr_node(ReadAt ?s _))_)_=>localize(parse_read s)[expr_node e;stack k]end.
 - destruct o;match goal with |-located(Parse _ (expr_node(Calc ?o _ _))_)_=>localize(parse_op o)[expr_node a;expr_node b;stack k]end.
 - localize parse_select[expr_node c;expr_node a;expr_node b;stack k].
Qed.
Lemma program_case p k:located(Parse Program(program_node p)k)(NetSourceProgram.step(Parse Program(program_node p)k)).
Proof. destruct p as [a b|r a p|c a b].
 - localize parse_publish[expr_node a;expr_node b;stack k].
 - destruct r;match goal with |-located(Parse _ (program_node(Assign ?r _ _))_)_=>localize(parse_assign r)[expr_node a;program_node p;stack k]end.
 - localize parse_branch[expr_node c;program_node a;program_node b;stack k].
Qed.
Lemma pushed p k:k<>End->located(Done p k)(NetSourceProgram.step(Done p k)).
Proof. destruct k;intro N;try contradiction.
 - destruct o;[localize(apply_unary DoHalf)[encode p;stack k]|destruct s;match goal with |-located(Done _(Unary ?op _))_=>localize(apply_unary op)[encode p;stack k]end].
 - destruct o;try match goal with s:arithmetic|-_=>destruct s end;try match goal with r:reg|-_=>destruct r end;destruct t;
    match goal with |-located(Done _(Next ?o ?t _ _))_=>localize(push_next o t)[encode p;b;stack k]end.
 - destruct o;try match goal with s:arithmetic|-_=>destruct s end;try match goal with r:reg|-_=>destruct r end;match goal with |-located(Done _(Finish ?op _ _))_=>localize(apply_binary op)[encode a;encode p;stack k]end.
 - destruct t;match goal with |-located(Done _(First ?t _ _ _))_=>localize(push_first t)[encode p;a;b;stack k]end.
 - destruct t;match goal with |-located(Done _(Second ?t _ _ _))_=>localize(push_second t)[encode c;encode p;b;stack k]end.
 - localize apply_choice[encode c;encode a;encode p;stack k].
Qed.
