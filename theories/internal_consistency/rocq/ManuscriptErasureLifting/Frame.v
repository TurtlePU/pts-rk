(** Fixed raw and six receivers. The input subject pays for each increase
    in depth when the proof descends through a binder. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticTermTowerBounds ArithmeticSubstitutionComposition ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticFormulaActions
 ArithmeticDomainSyntax ArithmeticNumericEnvelopes ArithmeticNaturalTotality ArithmeticAdditionOrder ArithmeticSuccessorDeductions
 ArithmeticCallArguments ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticStrongInduction.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptProbeDepth Require DepthCalls.
From ManuscriptErasureLifting Require Export Rebase.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation st:=subst_term.
Definition frame(e:env):=And(TypingProgram.model(e 0)(e 3)(Succ(e 2))(e 1))(And(model(e 2)(e 3)(Succ(e 2)))
 (And(model(e 5)(e 6)(Succ(e 5)))(And(TypingProgram.model(e 7)(e 6)(Succ(e 5))(e 8))
 (And(Le(Workspace.price(ceiling(e 4)))(e 5))(Le(Workspace.price(ceiling(e 4)))(e 7)))))).
Lemma frame_sub e s:subst_formula s(frame e)=frame(fun i=>st s(e i)).
Proof. unfold frame,TypingProgram.model,model,Workspace.price,ceiling,Storage.exponent;cbn [subst_formula];
 rewrite !ArithmeticLeastModelSubstitution.least_subst,!ArithmeticHornModelSubstitution.relative_operator_subst,
 !ArithmeticHornModelSubstitution.original_operator_subst,!ArithmeticTermTowerBounds.iterate_subst;cbn [st];rewrite ArithmeticNaturalTotality.ambient_subst;reflexivity. Qed.
Lemma frame_ren e f:rename_formula f(frame e)=frame(fun i=>rename_term f(e i)).
Proof. change(rename_formula f(frame(fun i=>st e(Var i)))=frame(fun i=>rename_term f(e i)));rewrite <-frame_sub,ArithmeticFormulaActions.rename_subst_formula,frame_sub;reflexivity. Qed.
Definition answer(e:env)n t y:=And(erases(e 7)(e 8)n t y)(Storage.paid t y).
Lemma answer_sub e n t y s:subst_formula s(answer e n t y)=answer(fun i=>st s(e i))(st s n)(st s t)(st s y).
Proof. unfold answer,erases,Storage.paid,Storage.exponent;cbn [subst_formula];rewrite fact_subst,ArithmeticNaturalTotality.envelope_subst;
 cbn [st];rewrite ArithmeticNaturalTotality.ambient_subst;reflexivity. Qed.
Lemma answer_ren e n t y f:rename_formula f(answer e n t y)=answer(fun i=>rename_term f(e i))(rename_term f n)(rename_term f t)(rename_term f y).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,answer_sub;unfold answer;rewrite !ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Definition spent n t:=Add n t.
Definition inside G e n t:=derives G(Le(spent n t)(e 4)).
Definition depth G e n t(h:inside G e n t):derives G(Le n(e 4)):=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G n t)h.
Definition subject G e n t(h:inside G e n t):derives G(Le t(e 4)):=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G n t)h.
Lemma child G e (bind:bool) n t a(h:inside G e n t)(lt:derives G(Le(Succ a)t)):inside G e (if bind then Succ n else n)a.
Proof.
 unfold inside,spent in *;eapply transitive;[|exact h];destruct bind.
 - eapply left_equality;[apply ArithmeticEquality.symmetry,ArithmeticSuccessorDeductions.left_successor|].
   eapply left_equality;[apply arithmetic,addition_successor|apply ArithmeticAdditionOrder.right_monotone,lt].
 - apply ArithmeticAdditionOrder.right_monotone,ArithmeticCallBounds.forget_successor,lt.
Qed.
Ltac frame_field h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in frame_field r].
Definition smaller G e d:=forall n t y,derives G(Le(Succ t)d)->inside G e n t->
 derives G(erases(e 0)(e 1)n t y)->derives G(answer e n t y).
