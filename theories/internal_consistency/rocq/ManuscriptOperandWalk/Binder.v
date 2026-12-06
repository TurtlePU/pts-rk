(** Advance the insertion, the grade map and the WF context together.
    Every width and both numeric insertion-table codes come from the
    parent task, including at an arbitrarily deeply retained lambda. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticPairSquaring ArithmeticSuccessorDeductions.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptErasureShift Require Import Resources.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptProbeTelescope Require TypedContext.
From ManuscriptSignedShift Require RawBuild.
From ManuscriptPassSubstitution Require GradeSplice.
From ManuscriptOperandInsertion Require Grades TypeLookup Entered TelescopePrice.
From ManuscriptOperandWeakening Require Install Conversion.
From ManuscriptOperandWalk Require Import WalkCalls.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation ext:=TypingProgram.extend.
Theorem lift G p a w A (t:task G p intro_lam a w)(shift:derives G(graph(p 6)(p 7)(w 1)(a 5)A)):
 derives G(frame p(Succ(a 0))(ext(a 1)(a 5))(ext(a 2)(a 9))(Succ(w 1))(ext(w 2)A)(ext(w 3)(a 9))).
Proof.
 pose(src:=origin t);pose(S:=services src);pose(F:=funds S);pose(M:=base _ _ F);pose(fr:=context t).
 pose(n:=locals src 0 ltac:(cbn;lia));pose(d:=locals src 1 ltac:(cbn;lia));pose(ann:=locals src 5 ltac:(cbn;lia));pose(g:=locals src 9 ltac:(cbn;lia)).
 pose(kn:=and_left _ _ _ fr);pose(child:=recursive src 0 _ _ eq_refl);pose(nu:=original_rows src 0 _ _ eq_refl).
 pose(old:=TypedContext.from_typing _ _ _ _ _ _ _ _ _ _ _ _ (source_six _ _ M)child).
 pose(fits:=ctx_fields _ _ _ _ _ _ _ _ S n fr).
 pose(inside:=transitive _ _ _ _ (ArithmeticPairSquaring.lower G(p 16))(shifted_room S)).
 pose(srcpay:=transitive _ _ _ _ (source_room S)inside).
 pose(a0:=transitive _ _ _ _ (ShiftFrame.size _ _ _ _ _ _ (shift_raw _ _ M)shift)
    (transitive _ _ _ _ (ArithmeticPairSquaring.monotone _ _ _ (transitive _ _ _ _ ann(source_room S)))(shifted_room S))).
 pose(mk:=Entered.lift G(bank p)(p 17)(a 0)(a 1)(a 2)(w 2)(w 3)(w 1)(a 5)A(a 3)(a 9)F kn ltac:(
 collect;first[exact(and_left _ _ _ fits)|exact(and_right _ _ _ fits)|exact a0|exact(transitive _ _ _ _ n srcpay)])
 (address_room S) old ltac:(part fr) ltac:(part fr)nu shift).
 unfold frame;apply and_intro;[exact(ArithmeticSuccessorDeductions.successor_monotone _ _ _ kn)|].
 apply and_intro;[eapply(TelescopePrice.lift _ _ _ _ _ _ _ _ _ _ _ (shift_raw _ _ M));[part fr|exact(transitive _ _ _ _ ann(source_room S))|exact(transitive _ _ _ _ g(source_room S))|exact shift]|].
 apply and_intro;[exact(and_left _ _ _ mk)|];apply and_intro;[exact(and_right _ _ _ mk)|];apply and_intro.
 - eapply(TypeLookup.lift G(bank p)(p 18)(p 19)(p 18)(p 20)(p 17) _ _ _ _ _ _ (insertion_model S)ltac:(part fr)(to_end _ (bank p) _ _ F shift)).
   + collect;first[exact(and_left _ _ _ fits)|exact a0|exact(transitive _ _ _ _ (transitive _ _ _ _ kn n)srcpay)|eapply transitive;[first[exact ann|exact n|exact d]|exact srcpay]].
   + exact(insertion_room S).
 - eapply(Grades.lift _ _ _ _ _ _ _ _ _ (p 17) _ _ _ _ (source_six _ _ M)(target_six _ _ M)srcpay).
   + unfold GradeSplice.space;apply and_intro;[exact(and_right _ _ _ fits)|apply and_intro;[exact(transitive _ _ _ _ g srcpay)|]].
     eapply transitive;[exact(address_room S)|eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 256)|exact(six_room _ _ M)]].
   + part fr.
Qed.
Print Assumptions lift.
