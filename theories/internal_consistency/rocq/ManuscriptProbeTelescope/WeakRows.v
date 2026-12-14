(** Supply the local rule proof with the literal clause registers and the
    induction result for each actual typing child. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerFacts
 ArithmeticCheckerProgram ArithmeticLogicalDeductions ArithmeticFactTransport ArithmeticEquality
 ArithmeticFusedSymbolicVectorClock ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticTypedSourceApplicationRules.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingRows TypingViews GradeInduction.
From ManuscriptArithmeticTyping Require ErasureFunctionViews.
From ManuscriptProbeTelescope Require WeakState WeakGoal TypingInduction ClockEquality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation env:=WeakState.env. Local Abbreviation act:=WeakState.act. Local Abbreviation rn:=rename_term.
Local Abbreviation regs:=TypingInduction.regs. Local Abbreviation value:=ArithmeticFusedSymbolicVectorClock.value.
Local Abbreviation op:=ArithmeticCheckerProgram.Rule.
Definition head k a:=snd(head_row k a).
Definition output p xs F L:=typed(p 4)(p 5)(Succ(nth 0 xs Zero))F L(nth 3 xs Zero)(nth 4 xs Zero)(nth 5 xs Zero)(nth 6 xs Zero).
Definition children G p k a:=forall j ys,nth_error(recursive_rows k a)j=Some(op,ys)->
 derives G(value 7 WeakGoal.schema p(regs ys)).
Definition replay:=forall G (p a:env) k F L,In k types->derives G(WeakState.resources p)->
 derives G(fact(p 1)(Succ(p 0))op(head k a))->
 (forall j,j<arity k->derives G(Le(a j)(p 0)))->
 TypingViews.premises G(p 1)(Succ(p 0))(recursive_rows k a)->
 TypingViews.premises G(p 2)(Succ(p 3))(original k a)->children G p k a->
 derives G(Le F(p 10))->derives G(Le L(p 10))->
 derives G(WeakState.context p(a 0)(a 1)(a 2)F L)->derives G(output p(head k a)F L).
Local Ltac six k member:=destruct k;cbn in member;try solve [exfalso;intuition discriminate].
Local Ltac rename_fields:=cbv beta iota zeta delta [head head_row ErasureFunctionViews.move_query fst snd map TypingProgram.typing recursive_rows
 TypingProgram.er TypingProgram.raw_eq TypingProgram.wf TypingProgram.grade_at TypingProgram.prod TypingProgram.lam
 TypingProgram.ap TypingProgram.var TypingProgram.sort TypingProgram.node TypingProgram.extend];
 repeat first [rewrite ArithmeticBinaryConstructors.binary_rename|rewrite ArithmeticArgumentPruning.unary_rename|
 rewrite ArithmeticTypedSourceApplicationRules.codes_rename|progress cbn [map rn]];reflexivity.
Lemma head_ren k a f (member:In k types):map(rn f)(head k a)=head k(act f a).
Proof. six k member;rename_fields. Qed.
Lemma child_ren k a f (member:In k types):map(ErasureFunctionViews.move_query f)(recursive_rows k a)=recursive_rows k(act f a).
Proof. six k member;rename_fields. Qed.
Lemma raw_ren k a f (member:In k types):map(ErasureFunctionViews.move_query f)(original k a)=original k(act f a).
Proof. six k member;reflexivity. Qed.
Lemma reg_ren xs i f:rn f(regs xs i)=regs(map(rn f)xs)i.
Proof. destruct i as [|[|[|[|[|[|[|i]]]]]]];cbn [regs nth];try (symmetry;apply ArithmeticArgumentPruning.nth_rename);
 destruct i;reflexivity. Qed.
Lemma earlier G J p k a f (m:moves G J f)(member:In k types)(I:children G p k a):
 children J(act f p) k(act f a).
Proof. intros j ys hit;rewrite <-(child_ren _ _ _ member),nth_error_map in hit.
 destruct (nth_error(recursive_rows k a)j) as [[o ts]|]eqn:eq;inversion hit;subst.
 pose proof(m _ (I j _ eq))as D;rewrite ArithmeticFusedSymbolicVectorClock.value_ren in D.
 eapply(eq_rect _ (derives J) D _);apply ArithmeticFusedSymbolicVectorClock.value_ext;[reflexivity|intros;apply reg_ren].
Qed.
Lemma exact_input G p a x k (member:In k types)(P:derives G(TypingInduction.judgment p x))
 (F:forall j,derives G(Eq(nth j(head k a)Zero)(nth j(TypingInduction.fields_of x)Zero))):
 derives G(fact(p 1)(Succ(p 0))op(head k a)).
Proof. eapply(ArithmeticFactTransport.transport _ _ _ _ (TypingInduction.fields_of x));[|exact P].
 six k member;repeat split;first [apply ArithmeticEquality.symmetry;first [exact(F 0)|exact(F 1)|exact(F 2)|exact(F 3)|exact(F 4)|exact(F 5)|exact(F 6)]|exact tt].
Qed.
Theorem cases (local:replay):TypingInduction.handles WeakGoal.schema (WeakState.resources Var).
Proof.
 intros G p a x k member M env0 orig bounds F C O I.
 rewrite WeakState.setup_sub in env0.
 eapply(ClockEquality.transfer _ 7 _ p (regs(head k a)) x).
 { intros [|[|[|[|[|[|[|i]]]]]]] bound;try lia;
   first [exact(F 3)|exact(F 0)|exact(F 1)|exact(F 2)|exact(F 4)|exact(F 5)|exact(F 6)]. }
 rewrite WeakGoal.at_fields;apply WeakGoal.introduce;intros J f m D E db eb context.
 pose proof(m _ (exact_input _ _ _ _ _ member orig F))as canonical;rewrite fact_rename,head_ren in canonical by exact member.
 pose proof(m _ env0)as r;rewrite WeakState.setup_ren in r.
 pose proof(ErasureFunctionViews.move_premises _ _ _ _ _ _ m C)as c1;rewrite child_ren in c1 by exact member.
 pose proof(ErasureFunctionViews.move_premises _ _ _ _ _ _ m O)as o1;rewrite raw_ren in o1 by exact member.
 pose proof(earlier _ _ p _ _ _ m member I)as i1.
 assert (d:derives J(output(act f p)(head k(act f a))D E)).
 { apply(local _ _ _ _ _ _ member r canonical (fun j h=>m _ (bounds j h)) c1 o1 i1 db eb).
   six k member;exact context. }
 unfold output in d;rewrite <-(head_ren _ _ _ member),!ArithmeticArgumentPruning.nth_rename in d.
 exact d.
Qed.
Print Assumptions cases.
