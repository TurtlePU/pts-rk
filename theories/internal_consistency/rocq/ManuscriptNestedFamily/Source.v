(** The physical argument equality supplies the context. The generated typing
    supplies its own key and height; only the height is charged to slot 1. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require CutCredit MeasuredRow RuleGraph.
From ManuscriptFormationDepth Require Recurrence.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationRules ArithmeticTypedSourceContextOrigin ArithmeticTypedSourceTreeViews
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticModelCarrier ArithmeticDomainSyntax
 ArithmeticCallSyntax ArithmeticTermTowerBounds ArithmeticProductComparison ArithmeticAdditionOrder ArithmeticAdditionCancellation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation rr W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation U:=(unary TSort).
Local Abbreviation rn:=rename_term.
Definition operand (e:env):=tj(e 3)(e 4)(e 7)(e 6).
Definition family (e:env):=tj(e 10)(ext(e 4)(e 6))(e 8)(U(e 11)).
Definition seed (e:env):=cj(e 3)(e 4).
Definition result (e:env):=tj(e 3)(e 4)(e 9)(U(e 11)).
Definition seed_ren e f:rn f(seed e)=seed(act f e).
Proof. unfold seed,cj;rewrite ArithmeticArgumentPruning.unary_rename,ArithmeticCallSyntax.pair_rename;reflexivity. Qed.
Lemma family_ren e f:rn f(family e)=family(act f e).
Proof. unfold family;rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma operand_ren e f:rn f(operand e)=operand(act f e).
Proof. apply ArithmeticTypedSourceTreeViews.tj_rename. Qed.
Lemma result_ren e f:rn f(result e)=result(act f e).
Proof. unfold result;rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
(* 0-2 common width, raw and depth tables. 3-9 d,D,n,A,u,B,Y.
   10-12 ds,g,j. 13-17 operand key/height, body key/height, context key.
   18-22 parent key, destination digit, physical operator and operand keys, right argument. *)
Record data G (e:env):Type:=Data {
 raw:derives G(model(e 0)(e 1)(Succ(e 0)));dim:derives G(Depth.model(e 0)(e 2));
 number:derives G(rr(e 0)(e 1)Natural[e 3;e 5]);context:derives G(rr(e 0)(e 1)Context[e 5;e 4]);
 scope:derives G(rr(e 0)(e 1)Scope[e 5;e 7]);next:derives G(rr(e 0)(e 1)Natural[e 10;Succ(e 5)]);
 grade:derives G(rr(e 0)(e 1)Natural[e 11;e 12]);cut:derives G(rr(e 0)(e 1)Substitute[Zero;e 7;e 8;e 9]);
 typed:derives G(rr(e 0)(e 1)Tree[e 13;operand e]);arg_depth:derives G(Depth.tree(e 0)(e 2)(e 13)(e 14));
 formed:derives G(rr(e 0)(e 1)Tree[e 15;family e]);family_depth:derives G(Depth.tree(e 0)(e 2)(e 15)(e 16));
 origin:derives G(rr(e 0)(e 1)Tree[e 17;seed e]);
 equality:derives G(rr(e 0)(e 1)Tree[e 21;ej(e 3)(e 4)(e 7)(e 22)(e 6)]);
 seed_price:le G(e 17)(e 21);arg_price:le G(e 14)(e 21);
 charge:le G(CutCredit.cut(e 21)(e 14)(e 16))(e 18);cap:le G(e 18)(e 0);
 room:le G(ArithmeticTermTowerBounds.iterate 2442(e 0))(e 19)
}.
Lemma move G J f e (m:mv G J f)(D:data G e):data J(act f e).
Proof.
 destruct D as [M N d C su ds g cut arg ha fam hf ctx eqn sq kq fee cap rise].
 pose proof(m _ M)as M';rewrite model_rename in M'.
 pose proof(m _ N)as N';rewrite Depth.model_ren in N'.
 pose proof(m _ ha)as ha';unfold Depth.tree in ha';rewrite DepthView.row_ren in ha'.
 pose proof(m _ hf)as hf';unfold Depth.tree in hf';rewrite DepthView.row_ren in hf'.
 pose proof(m _ rise)as wide;cbn [rename_formula]in wide;rewrite ArithmeticTermTowerBounds.iterate_rename in wide.
 constructor;first[exact M'|exact N'|exact ha'|exact hf'|exact wide|exact(m _ sq)|exact(m _ kq)|exact(m _ fee)|exact(m _ cap)|
 match goal with t:derives _ (fact _ _ _ _) |- _=>
 let z:=fresh in pose proof(m _ t)as z;rewrite fact_rename in z;cbn [map rename_term]in z;
 rewrite ?operand_ren,?family_ren,?seed_ren,?ArithmeticTypedSourceApplicationRules.ej_rename in z;exact z end].
Qed.
Theorem payment G a p q s k h (ctx:le G s q)(arg:le G k q)(fam:le G h p):
 le G(CutCredit.cut s k h)(RuleGraph.digit RuleGraph.application_eq a[p;q]).
Proof.
 eapply transitive;[|exact(Recurrence.two G _ _ [p;q] 1 0 q p q h eq_refl eq_refl(reflexive _ _)fam)].
 eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
 apply ArithmeticAdditionOrder.monotone;[exact ctx|apply ArithmeticProductComparison.monotone;
  [apply ArithmeticAdditionOrder.right_monotone;exact arg|apply reflexive]].
Qed.
Print Assumptions payment.
