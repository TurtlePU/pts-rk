(** Recover the subject Scope of a six certificate at a prescribed raw
    receiver. Its compact price depends only on the two fields of Scope. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerFacts ArithmeticCheckerProgram
 ArithmeticStructuralCallBounds ArithmeticCallBounds ArithmeticTreeCodes ArithmeticPairDeductions
 ArithmeticNumeralDeductions ArithmeticDiscreteOrder ArithmeticScopePolynomialRecovery ArithmeticCallSyntax.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptArithmeticPass Require RawViews.
From ManuscriptFixedPass Require Allocation.
From ManuscriptCompactRaw Require Bank.
From ManuscriptErasureShift Require Resources.
From ManuscriptSignedShift Require ShiftFrame.
From ManuscriptOperandScope Require Classifier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation md:=RawViews.old.
Local Abbreviation cap:=ArithmeticScopePolynomialRecovery.capacity.
Definition address n t:=invoke Scope[n;t].
Lemma address_ren n t f:rn f(address n t)=address(rn f n)(rn f t).
Proof. apply ArithmeticCallSyntax.invoke_rename. Qed.
Lemma key G V H n D E c t T g (input:derives G(typed V H n D E c t T g)):
 derives G(Le(address n t)V).
Proof.
 eapply transitive;[|exact(ArithmeticDiscreteOrder.reflects _ _ _(and_left _ _ _ input))].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact(ArithmeticNumeralDeductions.order 8 2 ltac:(lia) G)|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 do 3 (eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]).
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|apply zero].
Qed.
Theorem scope G V H W R n D E c t T g B S (raw:derives G(md W R))(six:derives G(TypingProgram.model V R(Succ W)H))
 (input:derives G(typed V H n D E c t T g))(dst:derives G(md B S))
 (room:derives G(Le(cap(address n t))B)):derives G(RawViews.sc B S n t).
Proof.
 eapply(Bank.with_donor _ _ _ _ _ _ raw six);intros J f a mv V' H' W' R' funds.
 pose proof(mv _ input)as read;unfold typed in read;rewrite fact_rename in read;cbn [map rn] in read.
 rewrite <-V',<-H' in read.
 pose(sc:=and_left _ _ _(Classifier.scope _ a _ _ _ _ _ _ _ funds read)).
 pose(src:=ShiftFrame.scope_raw _ _ (Resources.base _ _ funds)).
 pose proof(mv _ dst)as m;rewrite Allocation.old_ren in m.
 pose proof(mv _ room)as fee;cbn [rename_formula]in fee;rewrite ArithmeticScopePolynomialRecovery.capacity_rename,address_ren in fee.
 rewrite RawViews.sc_ren;eapply ArithmeticScopePolynomialRecovery.recover;[exact src|exact m|exact fee|exact sc|apply reflexive].
Qed.
Print Assumptions scope.
