(** Course-of-values induction on the physical certificate only. Local
    rules receive the canonical typing head, its actual premises and a
    bounded universal for each strictly smaller physical typing child. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticFusedSymbolicVectorClock
 ArithmeticParallelPassObservation ArithmeticInductionSyntax ArithmeticFormulaActions ArithmeticArgumentPruning.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews TypingRows GradeInduction.
From ManuscriptArithmeticTyping Require ErasureFunctionViews.
From ManuscriptProbeTelescope Require LocalRows TypingInduction ClockEquality WeakRows.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptErasureShift Require Import Resources.
From ManuscriptOperandWalk Require Import WalkState WalkGoal.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation regs:=TypingInduction.regs.
Local Abbreviation head:=WeakRows.head. Local Abbreviation op:=ArithmeticCheckerProgram.Rule.
Definition coordinates k a:=regs(head k a).
Record site G p k a:Type:={
 licensed:In k types; services:support G p;
 source_row:derives G(fact(p 1)(Succ(p 0))op(head k a));
 locals:forall i,i<arity k->derives G(Le(a i)(p 0));
 recursive:premises G(p 1)(Succ(p 0))(recursive_rows k a);
 original_rows:premises G(p 2)(Succ(p 3))(original k a);
 earlier:forall j ys,nth_error(recursive_rows k a)j=Some(op,ys)->derives G(goal p(regs ys))
}.
Arguments licensed {_ _ _ _}. Arguments services {_ _ _ _}. Arguments source_row {_ _ _ _}.
Arguments locals {_ _ _ _}. Arguments recursive {_ _ _ _}. Arguments original_rows {_ _ _ _}. Arguments earlier {_ _ _ _}.
Lemma coordinates_ren k a f (hk:In k types)i:
 rn f(coordinates k a i)=coordinates k(mapped(rn f)a)i.
Proof. unfold coordinates;rewrite WeakRows.reg_ren,WeakRows.head_ren by exact hk;reflexivity. Qed.
Definition carry G J p k a f(m:moves G J f)(S:site G p k a):site J(mapped(rn f)p)k(mapped(rn f)a).
Proof.
 destruct S as [hk F row b C O I];constructor;[exact hk|exact(move _ _ _ _ m F)| |intros i h;exact(m _ (b i h))| | |].
 - pose proof(m _ row)as r;rewrite fact_rename,WeakRows.head_ren in r by exact hk;exact r.
 - pose proof(ErasureFunctionViews.move_premises _ _ _ _ _ _ m C)as c;rewrite WeakRows.child_ren in c by exact hk;exact c.
 - pose proof(ErasureFunctionViews.move_premises _ _ _ _ _ _ m O)as o;rewrite WeakRows.raw_ren in o by exact hk;exact o.
 - intros j ys h;change(nth_error(recursive_rows k(WeakState.act f a))j=Some(op,ys)) in h.
   rewrite <-(WeakRows.child_ren _ _ _ hk),nth_error_map in h.
   destruct(nth_error(recursive_rows k a)j)as [[b0 ts]|]eqn:hit;inversion h;subst.
   pose proof(m _ (I j ts hit))as t;unfold goal in *;rewrite ArithmeticFusedSymbolicVectorClock.value_ren in t.
   eapply(eq_rect _ (derives J)t _);apply ArithmeticFusedSymbolicVectorClock.value_ext;[reflexivity|intros;apply WeakRows.reg_ren].
Defined.
Definition branch k:=forall G p a w,site G p k a->derives G(inputs p(coordinates k a)w)->derives G(answer p(coordinates k a)w).
Definition dispatch:=forall k,In k types->branch k.
Lemma step (route:dispatch) G p d(F:support G p)(I:derives G(TypingInduction.earlier schema p d)):
 derives G(ArithmeticFusedSymbolicVectorClock.row 6(p 0)(TypingInduction.body schema)p d).
Proof.
 apply ArithmeticFusedSymbolicVectorClock.intro;intros J f x mv fit code.
 rewrite TypingInduction.body_at;apply imp_intro.
 pose(mc:=fun A(h:derives G A)=>under _ (TypingInduction.judgment(mapped(rn f)p)x) _ (mv _ h)).
 pose(S:=move _ _ _ _ mc F).
 eapply(LocalRows.inspect _ _ _ _ _ types op (TypingInduction.fields_of x) _ type_group type_family
 (source_six _ _(base _ _(funds S)))(here _ _)).
 intros k hk L g a mg bounds fields child raw0.
 pose(pp:=mapped(rn g)(mapped(rn f)p));pose(xx:=mapped(rn g)x).
 pose(m0:=fun A(h:derives G A)=>mg _ (mc A h)).
 pose(S1:=move _ _ _ _ mg S).
 pose proof(mg _ (here _ (TypingInduction.judgment(mapped(rn f)p)x)))as J0.
 unfold TypingInduction.judgment in J0;rewrite fact_rename in J0.
 assert(fields':forall i,derives L(Eq(nth i(head k a)Zero)(nth i(TypingInduction.fields_of xx)Zero))).
 { intro i;pose proof(fields i)as t;rewrite <-ArithmeticArgumentPruning.nth_rename in t;exact t. }
 assert(site0:site L pp k a).
 { constructor;[exact hk|exact S1|exact(WeakRows.exact_input _ _ _ _ _ hk J0 fields')|exact bounds|exact child|exact raw0|].
   intros j ys hit;pose proof(m0 _ I)as I2;rewrite !TypingInduction.earlier_ren in I2.
   pose proof(mg _ (under _ (TypingInduction.judgment(mapped(rn f)p)x) _ code))as eqd.
   pose proof(ArithmeticPrefixRules.use_row _ _ _ _ I2(ArithmeticOrderDeductions.right_equality _ _ _ _
    (ArithmeticEquality.transitivity _ _ _ _ (fields 3)eqd)(TypingInduction.decreases _ _ _ _ _ hit)))as rec.
   unfold TypingInduction.property in rec;rewrite ArithmeticFusedSymbolicVectorClock.inst_row in rec.
   apply(TypingInduction.use_row _ schema pp(regs ys));[unfold TypingInduction.judgment;rewrite(TypingInduction.child_shape _ _ _ _ hit);exact(child j _ _ hit)|exact rec]. }
 rewrite ArithmeticFusedSymbolicVectorClock.value_ren.
 eapply(ClockEquality.transfer _ 7 _ pp(coordinates k a) xx).
 { intros [|[|[|[|[|[|[|i]]]]]]] h;try lia;first[exact(fields' 3)|exact(fields' 0)|exact(fields' 1)|exact(fields' 2)|exact(fields' 4)|exact(fields' 5)|exact(fields' 6)]. }
 apply pack;intros N l w ml fits inp.
 unfold inputs,mapped in inp;repeat rewrite coordinates_ren in inp by exact hk.
 unfold answer,mapped;repeat rewrite coordinates_ren by exact hk.
 exact(route k hk N _ _ w(carry _ _ _ _ _ _ ml site0)inp).
Qed.
Theorem run (route:dispatch) G p x (F:support G p)(T:derives G(TypingInduction.judgment p x)):derives G(goal p x).
Proof.
 assert(H:derives G(All(TypingInduction.property schema p))).
 { apply ArithmeticStrongInduction.course_of_values.
   - apply ArithmeticFusedSymbolicVectorClock.bounded_row,bounded_imp;[apply fact_bounded|exact WalkGoal.small].
   - apply all_intro,imp_intro;apply(step route _ (ArithmeticParallelPassObservation.ren S p)(Var 0)).
     + apply(move G _ p S);[intros A h;apply under,renaming,h|exact F].
     + unfold TypingInduction.earlier,ArithmeticInductionSyntax.past,ArithmeticInductionSyntax.insert;rewrite <-TypingInduction.property_ren;apply here. }
 pose proof(all_elim _ _ (x 0)H)as cell;unfold TypingInduction.property in cell;rewrite ArithmeticFusedSymbolicVectorClock.inst_row in cell.
 exact(TypingInduction.use_row _ _ _ _ T cell).
Qed.
Print Assumptions run.
