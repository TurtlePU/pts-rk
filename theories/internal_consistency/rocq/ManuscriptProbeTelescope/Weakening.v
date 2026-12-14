(** Add a fresh oldest variable throughout a six-rule typing certificate.
    The certificate, subject, classifier and grade retain their exact codes. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticLogicalDeductions ArithmeticOrderDeductions.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingRows TypingViews GradeInduction.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptProbeTelescope Require WeakState WeakRows WeakInstall WeakPremises WeakGoal TypedContext TypingInduction LookupMap.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Ltac copy_raw R O i:=apply and_intro;[exact(WeakPremises.raw _ _ R _ _ (O i _ _ eq_refl))|].
Theorem replay:WeakRows.replay.
Proof.
 intros G p a k F L member R row bounds C O I fb lb state.
 eapply(WeakInstall.write _ _ _ _ _ _ member R row bounds fb lb).
 all:destruct k;cbn in member;try solve [exfalso;intuition discriminate].
 - apply and_intro;[WeakState.take state|apply eq_reflexivity].
 - apply and_intro;[WeakState.take state|apply and_intro;[|apply eq_reflexivity]].
   eapply(LookupMap.use _ Maximum (p 0)(p 1)(p 4)(p 5)(a 2)L);[WeakState.take state|exact(C 1 _ _ eq_refl)].
 - apply and_intro;[WeakState.take state|];do 2 (apply and_intro;[eapply(WeakPremises.code _ _ R);
     first [exact(C 1 _ _ eq_refl)|exact(C 2 _ _ eq_refl)]|]);apply eq_reflexivity.
 - apply and_intro;[|apply eq_reflexivity].
   apply(WeakPremises.recurse G p R intro_lam a 0 _ _ _ eq_refl C I).
   eapply(WeakPremises.binder G p R _ _ _ _ _ _ (a 3) _ (a 8) (a 6) (a 7) (a 10));
   [exact state|exact(C 0 _ _ eq_refl)|exact(O 0 _ _ eq_refl)|exact(bounds 5 ltac:(cbn;lia))|exact(bounds 9 ltac:(cbn;lia))].
 - apply and_intro;[exact(WeakPremises.recurse G p R elim_app a 0 _ F L eq_refl C I state)|].
   apply and_intro;[exact(WeakPremises.recurse G p R elim_app a 1 _ F L eq_refl C I state)|apply eq_reflexivity].
 - apply and_intro;[exact(WeakPremises.recurse G p R conversion a 0 _ F L eq_refl C I state)|].
   do 2 (apply and_intro;[eapply(WeakPremises.code _ _ R);first [exact(C 1 _ _ eq_refl)|exact(C 2 _ _ eq_refl)]|]).
   apply and_intro;[exact(WeakPremises.signed _ _ R _ _ _ _ (C 3 _ _ eq_refl))|apply eq_reflexivity].
 - apply and_intro;[exact(WeakPremises.raw _ _ R _ _ (O 0 _ _ eq_refl))|apply eq_reflexivity].
 - apply and_intro;[exact(WeakPremises.raw _ _ R _ _ (O 0 _ _ eq_refl))|apply and_intro;[|apply eq_reflexivity]].
   eapply(LookupMap.use _ Lookup (p 3)(p 2)(p 6)(p 7)(a 1)F);[WeakState.take state|exact(O 1 _ _ eq_refl)].
 - copy_raw R O 0. copy_raw R O 1. copy_raw R O 2. copy_raw R O 3. apply eq_reflexivity.
 - copy_raw R O 0. copy_raw R O 1. copy_raw R O 2. apply eq_reflexivity.
 - copy_raw R O 0. copy_raw R O 1. copy_raw R O 2. copy_raw R O 3. apply eq_reflexivity.
 - apply eq_reflexivity.
Qed.
Theorem from_typing G p n D E c t T g F L (R:derives G(WeakState.resources p))
 (J:derives G(typed(p 0)(p 1)n D E c t T g))(ctx:derives G(WeakState.context p n D E F L)):
 derives G(typed(p 4)(p 5)(Succ n)F L c t T g).
Proof.
 pose(x:=fun j=>nth j [c;n;D;E;t;T;g] Zero).
 assert (M:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1))) by
  (pose proof(and_left _ _ _ R)as tables;WeakState.take tables).
 pose proof(TypingInduction.over_typing WeakGoal.schema (WeakState.resources Var) WeakGoal.bounded_schema
  (WeakRows.cases replay) G p x M ltac:(rewrite WeakState.setup_sub;exact R) J)as U.
 rewrite WeakGoal.at_fields in U.
 pose proof(Workspace.field _ _ _ _ _ 0 J)as depth.
 pose proof(and_left _ _ _ ctx)as sizes.
 eapply(WeakGoal.use G p x F L U);[| |exact ctx].
 all:eapply ArithmeticOrderDeductions.transitive;[eapply ContextSize.fits;
  [exact depth|first [exact(and_left _ _ _ sizes)|exact(and_right _ _ _ sizes)]]|WeakState.take R].
Qed.
Print Assumptions from_typing.
