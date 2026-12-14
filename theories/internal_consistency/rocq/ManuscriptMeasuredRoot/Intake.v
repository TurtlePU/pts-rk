(** Separate the original slot which supplies the context from the
    independently chosen proof and measured height of the operand. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationDepth Require Recurrence.
From ManuscriptFormationGraph Require CutCodomain CutCredit RuleGraph.
From ManuscriptFormationHeight Require Depth.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceContextOrigin ArithmeticAdditionOrder
 ArithmeticProductComparison ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation rr W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation rn:=rename_term.
Module Origin := ArithmeticTypedSourceContextOrigin.ArithmeticTypedSourceContextOrigin.

(** Registers d,D,n,ds,A,u,t,B,x,Y.  Both substituted endpoints are
    specified by actual raw rows at cutoff zero. *)
Definition operand (a:env):=tj(a 0)(a 1)(a 5)(a 4).
Definition body (a:env):=tj(a 3)(binary GExtend(a 1)(a 4))(a 6)(a 7).
Definition result (a:env):=tj(a 0)(a 1)(a 8)(a 9).
Definition price:=CutCredit.cut.
Lemma slot G k a ps i j q p hu hb (u_slot:nth_error ps i=Some q)(b_slot:nth_error ps j=Some p)
 (u_fit:le G hu q)(b_fit:le G hb p):le G(price q hu hb)(RuleGraph.digit k a ps).
Proof.
 eapply transitive;[|exact(Recurrence.two G _ _ ps i j q p q p u_slot b_slot(reflexive _ _)(reflexive _ _))].
 eapply transitive;[|apply CutCodomain.fee].
 apply ArithmeticAdditionOrder.right_monotone,ArithmeticProductComparison.monotone;
 [apply ArithmeticAdditionOrder.right_monotone,u_fit|exact b_fit].
Qed.
Definition origin W R (a:env) q kind payload:=rr W R Tree[q;Origin.form kind(a 0)(a 1)payload].
Lemma from_equality W R a q l r T:
 origin W R a q Origin.equal_case(pair_term l(pair_term r T))=rr W R Tree[q;ej(a 0)(a 1)l r T].
Proof. reflexivity. Qed.
Lemma from_typing W R a q u A:
 origin W R a q Origin.type_case(pair_term u A)=rr W R Tree[q;tj(a 0)(a 1)u A].
Proof. reflexivity. Qed.
Lemma operand_ren a f:rn f(operand a)=operand(act f a).
Proof. apply ArithmeticTypedSourceTreeViews.tj_rename. Qed.
Lemma body_ren a f:rn f(body a)=body(act f a).
Proof. unfold body;rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma result_ren a f:rn f(result a)=result(act f a).
Proof. apply ArithmeticTypedSourceTreeViews.tj_rename. Qed.
Record data G W R V H (a:env) cu hu cb hb q kind payload:=Data {
 raw:derives G(model W R(Succ W)); dim:derives G(Depth.model V H);
 original:derives G(origin W R a q kind payload);
 argument:derives G(rr W R Tree[cu;operand a]); argument_depth:derives G(Depth.tree V H cu hu);
 subject:derives G(rr W R Tree[cb;body a]); subject_depth:derives G(Depth.tree V H cb hb);
 numeral:derives G(rr W R Natural[a 0;a 2]); context:derives G(rr W R Context[a 2;a 1]);
 scope:derives G(rr W R Scope[a 2;a 5]); successor:derives G(rr W R Natural[a 3;Succ(a 2)]);
 term_cut:derives G(rr W R Substitute[Zero;a 5;a 6;a 8]); type_cut:derives G(rr W R Substitute[Zero;a 5;a 7;a 9])
}.
Arguments raw {_ _ _ _ _ _ _ _ _ _ _ _ _}.
Arguments dim {_ _ _ _ _ _ _ _ _ _ _ _ _}.
Arguments original {_ _ _ _ _ _ _ _ _ _ _ _ _}.
Arguments argument {_ _ _ _ _ _ _ _ _ _ _ _ _}.
Arguments argument_depth {_ _ _ _ _ _ _ _ _ _ _ _ _}.
Arguments subject {_ _ _ _ _ _ _ _ _ _ _ _ _}.
Arguments subject_depth {_ _ _ _ _ _ _ _ _ _ _ _ _}.
Arguments numeral {_ _ _ _ _ _ _ _ _ _ _ _ _}.
Arguments context {_ _ _ _ _ _ _ _ _ _ _ _ _}.
Arguments scope {_ _ _ _ _ _ _ _ _ _ _ _ _}.
Arguments successor {_ _ _ _ _ _ _ _ _ _ _ _ _}.
Arguments term_cut {_ _ _ _ _ _ _ _ _ _ _ _ _}.
Arguments type_cut {_ _ _ _ _ _ _ _ _ _ _ _ _}.
Theorem move G J f W R V H a cu hu cb hb q kind payload (m:mv G J f)
 (D:data G W R V H a cu hu cb hb q kind payload):
 data J(rn f W)(rn f R)(rn f V)(rn f H)(act f a)(rn f cu)(rn f hu)(rn f cb)(rn f hb)(rn f q)kind(rn f payload).
Proof.
 destruct D as [M T orig u uh b bh n ctx sc sn cut family];constructor.
 - pose proof(m _ M)as v;rewrite model_rename in v;exact v.
 - pose proof(m _ T)as v;rewrite Depth.model_ren in v;exact v.
 - pose proof(m _ orig)as v;unfold origin in v;rewrite fact_rename in v;cbn [map]in v;
   rewrite Origin.form_rename in v;exact v.
 - pose proof(m _ u)as v;rewrite fact_rename in v;cbn [map]in v;rewrite operand_ren in v;exact v.
 - pose proof(m _ uh)as v;unfold Depth.tree,Depth.row in v;rewrite fact_rename in v;exact v.
 - pose proof(m _ b)as v;rewrite fact_rename in v;cbn [map]in v;rewrite body_ren in v;exact v.
 - pose proof(m _ bh)as v;unfold Depth.tree,Depth.row in v;rewrite fact_rename in v;exact v.
 - pose proof(m _ n)as v;rewrite fact_rename in v;exact v.
 - pose proof(m _ ctx)as v;rewrite fact_rename in v;exact v.
 - pose proof(m _ sc)as v;rewrite fact_rename in v;exact v.
 - pose proof(m _ sn)as v;rewrite fact_rename in v;exact v.
 - pose proof(m _ cut)as v;rewrite fact_rename in v;exact v.
 - pose proof(m _ family)as v;rewrite fact_rename in v;exact v.
Qed.
Print Assumptions slot.
Print Assumptions move.
