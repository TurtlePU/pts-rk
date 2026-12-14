(** Open the bounded request only after the physical rule and its genuine
    child induction hypotheses have been recovered. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFusedSymbolicVectorClock
 ArithmeticFormulaActions ArithmeticEquality.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptProbeTelescope Require ClockEquality WeakRows WeakState TypingInduction.
From ManuscriptArithmeticTyping Require Import TypingRows TypingProgram TypingViews.
From ManuscriptArithmeticTyping Require ErasureFunctionViews.
From ManuscriptDeletionWalk Require Rules Services Abstraction.
From ManuscriptRetainedEntry Require Entry.
From ManuscriptRetainedChain Require Reached Point.
From ManuscriptRetainedRoot Require Coordinates.
From ManuscriptRetainedRecursive Require Step.
From ManuscriptRetainedWalk Require Driver.
From ManuscriptApplicationPrice Require Clocks.
From ManuscriptConversionPrice Require Reserve.
From ManuscriptConversionWalk Require Request.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation coords:=Rules.coords.
Local Abbreviation op:=ArithmeticCheckerProgram.Rule.
Local Abbreviation ambient:=Driver.ambient.
Definition branch k:=forall G p a w d h r,
 Reached.site G p(coords k a)w->Step.prices G p(coords k a)w d h->
 derives G(Reserve.extra w r d h)->derives G(Le(p 21)(p 25))->
 premises G(p 1)(Succ(p 0))(recursive_rows k a)->premises G(p 2)(Succ(p 3))(original k a)->
 (forall j ys,nth_error(recursive_rows k a)j=Some(op,ys)->derives G(Request.goal p(TypingInduction.regs ys)))->
 derives G(Step.selected p(coords k a)w d h).
Lemma dispatch (rule:forall k,In k types->branch k):TypingInduction.handles Request.schema ambient.
Proof.
 intros G p a x k hk model fixed typed bounds fields children raw I.
 eapply(ClockEquality.transfer _ 7 _ p(coords k a)x).
 { intros [|[|[|[|[|[|[|i]]]]]]] hi;try lia;first[exact(fields 3)|exact(fields 0)|exact(fields 1)|
   exact(fields 2)|exact(fields 4)|exact(fields 5)|exact(fields 6)]. }
 apply Request.pack;intros J f w mv fits zero live price extra.
 assert(eqcoord:forall i,rn f(coords k a i)=coords k(act f a)i).
 { intro i;unfold Rules.coords;rewrite WeakRows.reg_ren,WeakRows.head_ren by exact hk;reflexivity. }
 pose proof(mv _ fixed)as funds;rewrite ArithmeticFormulaActions.rename_subst_formula in funds.
 change(derives J(And(subst_formula(act f p)(Services.fixed Var))
  (And(subst_formula(act f p)Entry.ambient)(Le(rn f(p 21))(rn f(p 25))))))in funds.
 pose proof(and_left _ _ _ funds)as banks;rewrite Services.fixed_sub in banks.
 pose proof(mv _ model)as old;rewrite model_ren in old.
 pose proof(mv _ (WeakRows.exact_input _ _ _ _ _ hk typed fields))as head;
 rewrite fact_rename,WeakRows.head_ren in head by exact hk.
 assert(at_head:derives J(TypingInduction.judgment(act f p)(coords k(act f a)))).
 { destruct k;cbn in hk;try solve[exfalso;intuition discriminate];exact head. }
 assert(agree:forall i,derives J(Eq(rn f(coords k a i))(coords k(act f a)i))).
 { intros;rewrite eqcoord;apply eq_reflexivity. }
 pose(sr:=Coordinates.move J(act f p)(act f(coords k a))(coords k(act f a))w(fun i _=>agree i)live).
 pose(site:=Reached.Site _ _ _ _ (and_left _ _ _(and_right _ _ _ funds)) banks old at_head sr zero fits).
 eapply(Point.grade_at J(act f p)(coords k(act f a))(act f(coords k a))w(w 16)(w 17)).
 { apply ArithmeticEquality.symmetry,agree. }
 eapply(rule k hk _ _ _ _ _ _ _ site).
 - eapply Point.prices_at;[exact price|apply ArithmeticEquality.symmetry,agree].
 - exact extra.
 - exact(and_right _ _ _(and_right _ _ _ funds)).
 - pose proof(ErasureFunctionViews.move_premises _ _ _ _ _ _ mv children)as t;rewrite WeakRows.child_ren in t by exact hk;exact t.
 - pose proof(ErasureFunctionViews.move_premises _ _ _ _ _ _ mv raw)as t;rewrite WeakRows.raw_ren in t by exact hk;exact t.
 - intros j ys hit;change(nth_error(recursive_rows k(WeakState.act f a))j=Some(op,ys))in hit.
   rewrite <-(WeakRows.child_ren _ _ _ hk),nth_error_map in hit.
   destruct(nth_error(recursive_rows k a)j)as [[o ts]|]eqn:found;inversion hit;subst.
   pose proof(mv _ (I j ts found))as t;rewrite ArithmeticFusedSymbolicVectorClock.value_ren in t.
   eapply(eq_rect _ (derives J)t _);apply ArithmeticFusedSymbolicVectorClock.value_ext;[reflexivity|intros;apply WeakRows.reg_ren].
Qed.
Print Assumptions dispatch.
