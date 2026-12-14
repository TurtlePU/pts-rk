(** Induction on the original six-rule certificate with a guarded request at each physical child. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerProgram ArithmeticFormulaActions ArithmeticFusedSymbolicVectorClock ArithmeticArgumentPruning.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingRows TypingViews GradeInduction.
From ManuscriptArithmeticTyping Require ErasureFunctionViews.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptProbeTelescope Require ClockEquality WeakRows WeakState TypingInduction.
From ManuscriptDeletionWalk Require Import Invariant Rules.
From ManuscriptDeletionReach Require Request.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation regs:=TypingInduction.regs.
Local Abbreviation op:=ArithmeticCheckerProgram.Rule.
Definition branch R C k:=forall G p a w,
 derives G(subst_formula p C)->derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1))->
 derives G(fact(p 1)(Succ(p 0))op(WeakRows.head k a))->
 (forall i,i<arity k->derives G(Le(a i)(p 0)))->
 premises G(p 1)(Succ(p 0))(recursive_rows k a)->premises G(p 2)(Succ(p 3))(original k a)->
 (forall j ys,nth_error(recursive_rows k a)j=Some(op,ys)->derives G(Request.goal R p(regs ys)))->
 (forall i,i<16->derives G(Le(w i)(p 25)))->
 derives G(Request.test R p(coords k a)w)->derives G(inputs p(coords k a)w)->derives G(answer p(coords k a)w).
Lemma dispatch R C (rule:forall k,In k types->branch R C k):TypingInduction.handles (Request.schema R) C.
Proof.
 intros G p a x k hk model ambient original bounds fields kids raw I.
 eapply(ClockEquality.transfer _ 7 _ p(coords k a)x).
 { intros [|[|[|[|[|[|[|i]]]]]]] hi;try lia;first[exact(fields 3)|exact(fields 0)|exact(fields 1)|
   exact(fields 2)|exact(fields 4)|exact(fields 5)|exact(fields 6)]. }
 apply Request.pack;intros J f w mv fits guarded req.
 assert(eqcoord:forall i,rn f(coords k a i)=coords k(mapped(rn f)a)i).
 { intro i;unfold coords;rewrite WeakRows.reg_ren,WeakRows.head_ren by exact hk;reflexivity. }
 unfold inputs,request,sizes,frame,credit,cut,mapped in req;repeat rewrite eqcoord in req.
 unfold answer,rows,mapped;repeat rewrite eqcoord.
 eapply(rule k hk J (mapped(rn f)p)(mapped(rn f)a)w).
 - pose proof(mv _ ambient)as t;rewrite ArithmeticFormulaActions.rename_subst_formula in t;exact t.
 - pose proof(mv _ model)as t;rewrite TypingViews.model_ren in t;exact t.
 - pose proof(mv _ (WeakRows.exact_input _ _ _ _ _ hk original fields))as t;rewrite fact_rename,WeakRows.head_ren in t by exact hk;exact t.
 - intros;apply(mv _ (bounds _ H)).
 - pose proof(ErasureFunctionViews.move_premises _ _ _ _ _ _ mv kids)as t;rewrite WeakRows.child_ren in t by exact hk;exact t.
 - pose proof(ErasureFunctionViews.move_premises _ _ _ _ _ _ mv raw)as t;rewrite WeakRows.raw_ren in t by exact hk;exact t.
 - intros j ys hit;change(nth_error(recursive_rows k(WeakState.act f a))j=Some(op,ys))in hit.
   rewrite <-(WeakRows.child_ren _ _ _ hk),nth_error_map in hit.
   destruct(nth_error(recursive_rows k a)j)as [[o ts]|]eqn:found;inversion hit;subst.
   pose proof(mv _ (I j ts found))as t;rewrite ArithmeticFusedSymbolicVectorClock.value_ren in t.
   eapply(eq_rect _ (derives J)t _);apply ArithmeticFusedSymbolicVectorClock.value_ext;[reflexivity|intros;apply WeakRows.reg_ren].
 - exact fits.
 - rewrite (Request.test_ext R _ _ _ _ _ _ (fun _=>eq_refl) (fun i _=>eqcoord i) (fun _ _=>eq_refl)) in guarded;exact guarded.
 - exact req.
Qed.
Theorem run R C (b:bounded R)(rule:forall k,In k types->branch R C k) G p x
 (model:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1)))(ambient:derives G(subst_formula p C))
 (old:derives G(TypingInduction.judgment p x)):derives G(Request.goal R p x).
Proof. exact(TypingInduction.over_typing (Request.schema R) C (Request.small R b)(dispatch R C rule)G p x model ambient old). Qed.

Print Assumptions run.
