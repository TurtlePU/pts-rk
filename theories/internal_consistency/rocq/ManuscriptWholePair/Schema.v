(** Bounded induction on the original proof number. The outer bound is
    independent of the width and code of every requested target table. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From ManuscriptWholePair Require Request.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptHeightEquality Require TraceEntry.
From ManuscriptArithmeticDecoration Require TagInductionRules.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Local Abbreviation rn:=rename_term.
Definition trace(e:env)i:=e(S(S i)).
Definition world G(e:env):=Agreement.trace G(trace e)(e 1).
Definition fit G(e v:env):=forall i,i<23->derives G(Le(v i)(e 0)).
Definition template(_:bool):=Request.job(fun i=>Var(26+i))(Var 25)(Var 23)Var.
Definition prior e c:=past(both 23 template)e c.
Lemma value b e c v:instance 23 template b e c v=Request.job(trace e)(e 1)c v.
Proof.
 unfold instance,template,Request.job;cbn[subst_formula];rewrite Request.inputs_sub,Request.result_sub;reflexivity.
Qed.
Definition query_template:=Request.inputs(fun i=>Var(26+i))(Var 25)(Var 23)Var.
Lemma query_value e c v:subst_formula(join 23 v(bind c e))query_template=Request.inputs(trace e)(e 1)c v.
Proof. unfold query_template;rewrite Request.inputs_sub;reflexivity. Qed.
Lemma inputs_ren e c v f:rename_formula f(Request.inputs(trace e)(e 1)c v)=
 Request.inputs(trace(act f e))(rn f(e 1))(rn f c)(act f v).
Proof.
 change(rn f(e 1))with(act f e 1);rewrite <-!query_value,ArithmeticFormulaActions.rename_subst_formula.
 apply subst_formula_ext;intro i;unfold join;destruct(i <? 23);[reflexivity|];destruct(i-23);reflexivity.
Qed.
Lemma result_ren v f:rename_formula f(Request.result v)=Request.result(act f v).
Proof.
 change(Request.result v)with(Request.result(RoundLogic.mapped(subst_term v)Var)).
 rewrite <-Request.result_sub,ArithmeticFormulaActions.rename_subst_formula,Request.result_sub;reflexivity.
Qed.
Lemma get G e c p v (ih:derives G(prior e c))(smaller:derives G(Le(Succ p)c))(fits:fit G e v)
 (req:derives G(Request.inputs(trace e)(e 1)p v)):derives G(Request.result v).
Proof. pose proof(child G 23 template true e c p v ih smaller fits)as step;rewrite value in step;exact(imp_elim _ _ _ step req). Qed.
Lemma move G J f e (m:mv G J f)(w:world G e):world J(act f e).
Proof.
 destruct w as [entry room tags];constructor.
 - pose proof(m _ entry)as t;rewrite TraceEntry.entry_ren in t;exact t.
 - pose proof(m _ room)as t;rewrite TraceEntry.comparison_room_ren in t;exact t.
 - pose proof(m _ tags)as t;rewrite TagInductionRules.model_ren in t;exact t.
Qed.
Definition step:=forall G e c v,world G e->derives G(prior e c)->derives G(Request.inputs(trace e)(e 1)c v)->derives G(Request.result v).
Section Fold.
Variable advance:step.
Local Lemma layer_at G e c (w:world G e)(P:derives G(prior e c)):
 derives G(at_index(layer 23 template true)e c).
Proof.
 unfold at_index,layer;rewrite ArithmeticUniversalBlocks.block_subst;apply introduce.
 pose(f:=fun j=>23+j).
 pose(m:=fun A (d:derives G A)=>push 23(e 0)G A d).
 pose proof(m _ P)as p;unfold ArithmeticQuantifierBlocks.raise,prior in p;rewrite past_ren in p.
 assert(F:derives (context 23(e 0)G)(instance 23 template true(act f e)(rn f c)Var)).
 { rewrite value;apply imp_intro.
   apply(advance _ (act f e)(rn f c)Var).
   - eapply(move G _ f e);[|exact w];intros A d;apply under;exact(m _ d).
   - apply under;exact p.
   - apply here. }
 unfold instance in F;refine(eq_rect _ (derives _) F _ _).
 apply subst_formula_ext;intro i;unfold join;destruct(i <? 23)eqn:E.
 - symmetry;apply ArithmeticGroundHornSyntax.lifts_before,Nat.ltb_lt,E.
 - apply Nat.ltb_ge in E;replace i with (23+(i-23))at 2 by lia.
   rewrite ArithmeticGroundHornSyntax.lifts_after;destruct(i-23);reflexivity.
Qed.
Theorem run G e c v (w:world G e)(fits:fit G e v)(req:derives G(Request.inputs(trace e)(e 1)c v)):
 derives G(Request.result v).
Proof.
 assert(all_keys:derives G(All(prop(both 23 template)e))).
 { apply ArithmeticStrongInduction.course_of_values.
   - apply ArithmeticFiniteSetActions.substitution_bounded,bounded_and;apply alls_bounded,Request.small.
   - apply all_intro,imp_intro;apply and_intro;apply layer_at.
     all:first[apply(move G _ S e(ArithmeticSourceModelWitnesses.under_binder _ _)w)|
      unfold prior,past,ArithmeticInductionSyntax.past,ArithmeticInductionSyntax.insert;rewrite prop_ren;apply here]. }
 pose proof(all_elim _ _ c all_keys)as t;rewrite prop_inst in t.
 pose proof(read G 23 template true e c v t fits)as job;rewrite value in job;exact(imp_elim _ _ _ job req).
Qed.
End Fold.
Print Assumptions run.
