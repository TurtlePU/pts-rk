(** The invariant quantifies over the two new telescope codes. Recursive
    uses under a binder can therefore supply their actual extended codes. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerFacts
 ArithmeticLogicalDeductions ArithmeticFusedSymbolicVectorClock ArithmeticClauseFormula ArithmeticClauseAssignments
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation.
From ManuscriptArithmeticTyping Require GradeInduction.
From ManuscriptProbeTelescope Require WeakState.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation env:=WeakState.env. Local Abbreviation act:=WeakState.act. Local Abbreviation sub:=WeakState.sub.
Local Abbreviation up:=ArithmeticClauseFormula.up. Local Abbreviation alls:=ArithmeticBoundedQuantifierBlocks.alls.
Local Abbreviation value:=ArithmeticFusedSymbolicVectorClock.value.
Definition point (p x:env) F L:=Imp (WeakState.context p (x 1)(x 2)(x 3)F L)
 (GradeInduction.typed(p 4)(p 5)(Succ(x 1))F L(x 0)(x 4)(x 5)(x 6)).
Definition lifted (p:env) i:=up 2 (p i).
Definition goal (p x:env):=alls 2 (p 10)(point(lifted p)(lifted x)(Var 1)(Var 0)).
Definition schema:=goal (fun i=>Var(7+i)) Var.
Lemma point_ext p x q y F L (E:forall i,p i=q i)(D:forall i,i<7->x i=y i):
 point p x F L=point q y F L.
Proof. unfold point,WeakState.context;rewrite !E;repeat rewrite D by lia;reflexivity. Qed.
Lemma point_sub p x F L s:subst_formula s(point p x F L)=point(sub s p)(sub s x)(subst_term s F)(subst_term s L).
Proof. unfold point,GradeInduction.typed;cbn [subst_formula];rewrite WeakState.context_sub,fact_subst;reflexivity. Qed.
Lemma goal_sub p x s:subst_formula s(goal p x)=goal(sub s p)(sub s x).
Proof. unfold goal;rewrite ArithmeticUniversalBlocks.block_subst,point_sub.
 f_equal;apply point_ext;intros;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma at_fields p x:value 7 schema p x=goal p x.
Proof. unfold value,schema;rewrite goal_sub;reflexivity. Qed.
Lemma bounded_schema:bounded schema.
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp;[apply WeakState.small|apply fact_bounded]. Qed.
Lemma use G p x F L (I:derives G(goal p x))(fb:derives G(Le F (p 10)))(lb:derives G(Le L(p 10)))
 (state:derives G(WeakState.context p (x 1)(x 2)(x 3)F L)):
 derives G(GradeInduction.typed(p 4)(p 5)(Succ(x 1))F L(x 0)(x 4)(x 5)(x 6)).
Proof.
 pose(a:=fun i=>match i with 0=>L|_=>F end).
 pose proof(ArithmeticUniversalBlocks.assigned 2 G (p 10) _ a ltac:(intros [|[|i]] lt;first [exact lb|exact fb|lia]) I)as P.
 rewrite point_sub in P.
 assert (eq:point(sub (ArithmeticLocalAssignments.assign 2 a)(lifted p))
    (sub (ArithmeticLocalAssignments.assign 2 a)(lifted x)) F L=point p x F L).
 { apply point_ext;intros;apply ArithmeticLocalAssignments.assign_up. }
 change (derives G (point(sub (ArithmeticLocalAssignments.assign 2 a)(lifted p))(sub (ArithmeticLocalAssignments.assign 2 a)(lifted x)) F L)) in P;rewrite eq in P;exact(imp_elim _ _ _ P state).
Qed.
Theorem introduce G p x (prove:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall F L,
 derives J(Le F (rename_term f(p 10)))->derives J(Le L(rename_term f(p 10)))->
 derives J(WeakState.context(act f p)(rename_term f(x 1))(rename_term f(x 2))(rename_term f(x 3))F L)->
 derives J(GradeInduction.typed(rename_term f(p 4))(rename_term f(p 5))(Succ(rename_term f(x 1)))F L
  (rename_term f(x 0))(rename_term f(x 4))(rename_term f(x 5))(rename_term f(x 6)))):
 derives G(goal p x).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 apply(prove _ (fun i=>2+i));[intros A d;apply under,ArithmeticBoundedQuantifierBlocks.push,d|
 apply under,ArithmeticClauseAssignments.variable_bound;cbn;lia|
 apply under,ArithmeticClauseAssignments.variable_bound;cbn;lia|apply here].
Qed.
Print Assumptions introduce.
Print Assumptions use.
