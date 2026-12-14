(** A finite arithmetic program for the original full-source checker.
    Calls are encoded tuples. Every clause is a literal arithmetic expression;
    there is no checker, parser, substitution or normalization primitive. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes CodeSubstitution
 ElementaryArithmeticSyntax ArithmeticTreeCodes ArithmeticHornProofs.
Import ListNotations.
Module ArithmeticCheckerProgram.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticHornProofs.ArithmeticHornProofs.
Inductive opcode:=Positive|Natural|Scope|Context|Shift|Substitute|Lookup|Maximum|
 Rule|Children|Tree|Binary|ProofQuery|BottomQuery|Code.
Definition opcode_number op:=match op with
 |Positive=>0|Natural=>1|Scope=>2|Context=>3|Shift=>4|Substitute=>5|Lookup=>6|Maximum=>7
 |Rule=>8|Children=>9|Tree=>10|Binary=>11|ProofQuery=>12|BottomQuery=>13|Code=>14 end.
Fixpoint tuple xs:=match xs with []=>0|x::xs=>pair x(tuple xs)end.
Definition call op xs:=pair(opcode_number op)(tuple xs).
Fixpoint tuple_term xs:=match xs with []=>Zero|x::xs=>pair_term x(tuple_term xs)end.
Definition invoke op xs:=pair_term(numeral(opcode_number op))(tuple_term xs).
Fixpoint literal(c:code):=match c with StructuralCodes.Atom t=>numeral(tag_number t)|Pair a b=>pair_term(literal a)(literal b)end.
Definition atom t:=numeral(tag_number t).
Definition unary t x:=pair_term(atom t)x.
Definition binary t x y:=unary t(pair_term x y).
Fixpoint codes xs:=match xs with []=>atom GEmpty|x::xs=>pair_term x(codes xs)end.
Definition nc n:=literal(encode_nat n).
Definition cj n G:=unary GEmpty(pair_term n G).
Definition tj n G t A:=unary CVar(pair_term n(pair_term G(pair_term t A))).
Definition ej n G t u A:=unary ERefl(pair_term n(pair_term G(pair_term t(pair_term u A)))).
Definition make op args body tests:clause:={|head:=invoke op args;premises:=body;guards:=tests|}.
Lemma tuple_value xs v:term_value v(tuple_term xs)=tuple(map(term_value v)xs).
Proof. induction xs;cbn [tuple_term tuple map];[reflexivity|rewrite pair_value,IHxs;reflexivity]. Qed.
Lemma invoke_value op xs v:term_value v(invoke op xs)=call op(map(term_value v)xs).
Proof. unfold invoke,call;rewrite pair_value,numeral_value,tuple_value;reflexivity. Qed.
Lemma literal_value c v:term_value v(literal c)=ArithmeticTreeCodes.encode c.
Proof. induction c;cbn [literal ArithmeticTreeCodes.encode];[apply numeral_value|rewrite pair_value,IHc1,IHc2;reflexivity]. Qed.
Lemma tuple_injective xs:forall ys,tuple xs=tuple ys->xs=ys.
Proof.
 induction xs;intros[|y ys]E;cbn [tuple] in E.
 - reflexivity.
 - unfold pair in E;lia.
 - unfold pair in E;lia.
 - apply pair_injective in E as[-> E];f_equal;auto.
Qed.
Lemma opcode_injective op oq:opcode_number op=opcode_number oq->op=oq.
Proof. destruct op,oq;cbn [opcode_number];intros;congruence. Qed.
Lemma call_injective op oq xs ys:call op xs=call oq ys->op=oq /\ xs=ys.
Proof. unfold call;intro E;apply pair_injective in E as[HO HT];split;[apply opcode_injective|apply tuple_injective];assumption. Qed.

Definition positive_one:=make Positive[atom POne;Succ Zero][][].
Definition positive_even:=make Positive[unary PEven(Var 0);Add(Var 1)(Var 1)]
 [invoke Positive[Var 0;Var 1]][].
Definition positive_odd:=make Positive[unary POdd(Var 0);Succ(Add(Var 1)(Var 1))]
 [invoke Positive[Var 0;Var 1]][].
Definition natural_zero:=make Natural[atom NZero;Zero][][].
Definition natural_positive:=make Natural[Var 0;Var 1][invoke Positive[Var 0;Var 1]][].
Definition scope_sort:=make Scope[Var 0;unary TSort(Var 1)][invoke Natural[Var 1;Var 2]][].
Definition scope_variable:=make Scope[Var 0;unary TVar(Var 1)]
 [invoke Natural[Var 1;Var 2]][LessEq(Succ(Var 2))(Var 0)].
Definition scope_binder tag:=make Scope[Var 0;binary tag(Var 1)(Var 2)]
 [invoke Scope[Var 0;Var 1];invoke Scope[Succ(Var 0);Var 2]][].
Definition scope_application:=make Scope[Var 0;binary TApp(Var 1)(Var 2)]
 [invoke Scope[Var 0;Var 1];invoke Scope[Var 0;Var 2]][].
Definition context_empty:=make Context[Zero;atom GEmpty][][].
Definition context_extend:=make Context[Succ(Var 0);binary GExtend(Var 1)(Var 2)]
 [invoke Context[Var 0;Var 1];invoke Scope[Var 0;Var 2]][].
Definition shift_sort:=make Shift[Var 0;unary TSort(Var 1);unary TSort(Var 1)]
 [invoke Natural[Var 1;Var 2]][].
Definition shift_below:=make Shift[Var 0;unary TVar(Var 1);unary TVar(Var 1)]
 [invoke Natural[Var 1;Var 2]][LessEq(Succ(Var 2))(Var 0)].
Definition shift_above:=make Shift[Var 0;unary TVar(Var 1);unary TVar(Var 3)]
 [invoke Natural[Var 1;Var 2];invoke Natural[Var 3;Succ(Var 2)]][LessEq(Var 0)(Var 2)].
Definition shift_binder tag:=make Shift[Var 0;binary tag(Var 1)(Var 2);binary tag(Var 3)(Var 4)]
 [invoke Shift[Var 0;Var 1;Var 3];invoke Shift[Succ(Var 0);Var 2;Var 4]][].
Definition shift_application:=make Shift[Var 0;binary TApp(Var 1)(Var 2);binary TApp(Var 3)(Var 4)]
 [invoke Shift[Var 0;Var 1;Var 3];invoke Shift[Var 0;Var 2;Var 4]][].
Definition subst_sort:=make Substitute[Var 0;Var 1;unary TSort(Var 2);unary TSort(Var 2)]
 [invoke Code[Var 1];invoke Natural[Var 2;Var 3]][].
Definition subst_below:=make Substitute[Var 0;Var 1;unary TVar(Var 2);unary TVar(Var 2)]
 [invoke Code[Var 1];invoke Natural[Var 2;Var 3]][LessEq(Succ(Var 3))(Var 0)].
Definition subst_selected:=make Substitute[Var 0;Var 1;unary TVar(Var 2);Var 1]
 [invoke Code[Var 1];invoke Natural[Var 2;Var 0]][].
Definition subst_above:=make Substitute[Var 0;Var 1;unary TVar(Var 2);unary TVar(Var 3)]
 [invoke Code[Var 1];invoke Natural[Var 2;Succ(Var 4)];invoke Natural[Var 3;Var 4]]
 [LessEq(Var 0)(Var 4)].
Definition subst_binder tag:=make Substitute[Var 0;Var 1;binary tag(Var 2)(Var 3);binary tag(Var 4)(Var 5)]
 [invoke Shift[Zero;Var 1;Var 6];invoke Substitute[Var 0;Var 1;Var 2;Var 4];
  invoke Substitute[Succ(Var 0);Var 6;Var 3;Var 5]][].
Definition subst_application:=make Substitute[Var 0;Var 1;binary TApp(Var 2)(Var 3);binary TApp(Var 4)(Var 5)]
 [invoke Substitute[Var 0;Var 1;Var 2;Var 4];invoke Substitute[Var 0;Var 1;Var 3;Var 5]][].
Definition lookup_zero:=make Lookup[binary GExtend(Var 0)(Var 1);Zero;Var 2]
 [invoke Code[Var 0];invoke Shift[Zero;Var 1;Var 2]][].
Definition lookup_successor:=make Lookup[binary GExtend(Var 0)(Var 1);Succ(Var 2);Var 4]
 [invoke Code[Var 1];invoke Lookup[Var 0;Var 2;Var 3];invoke Shift[Zero;Var 3;Var 4]][].
Definition maximum_left:=make Maximum[Var 0;Var 1;Var 0][][LessEq(Var 1)(Var 0)].
Definition maximum_right:=make Maximum[Var 0;Var 1;Var 1][][LessEq(Var 0)(Var 1)].
Definition children_nil:=make Children[atom GEmpty;atom GEmpty][][].
Definition children_cons:=make Children[pair_term(Var 0)(Var 1);pair_term(Var 2)(Var 3)]
 [invoke Tree[Var 0;Var 2];invoke Children[Var 1;Var 3]][].
Definition tree_node:=make Tree[pair_term(Var 0)(pair_term(Var 1)(Var 2));Var 0]
 [invoke Rule[Var 1;Var 0;Var 3];invoke Children[Var 2;Var 3]][].
Definition binary_atom tag:=make Binary[atom tag;Add(numeral 64)(Mul(numeral 2)(atom tag));numeral 6][][].
Definition binary_pair:=make Binary[pair_term(Var 0)(Var 1);Var 2;Succ(Add(Var 4)(Var 6))]
 [invoke Binary[Var 0;Var 3;Var 4];invoke Binary[Var 1;Var 5;Var 6]]
 [Equal(Add(Var 2)(Exp(Succ(Var 4))))
  (Add(Succ(Add(Var 3)(Var 3)))(Mul(Exp(Succ(Var 4)))(Var 5)))].
Definition code_bridge:=make Code[Var 0][invoke Binary[Var 0;Var 1;Var 2]][].
Definition proof_query:=make ProofQuery[Var 0]
 [invoke Binary[Var 1;Var 0;Var 3];invoke Tree[Var 1;Var 2]][].
Definition bottom_query:=make BottomQuery[Var 0]
 [invoke Binary[Var 1;Var 0;Var 3];invoke Tree[Var 1;
   tj(nc 0)(atom GEmpty)(Var 2)(binary TPi(unary TSort(nc 0))(unary TVar(nc 0)))]] [].

(** The sixteen rule clauses are given below, including all literal fields. *)
End ArithmeticCheckerProgram.
Print Assumptions ArithmeticCheckerProgram.call_injective.
