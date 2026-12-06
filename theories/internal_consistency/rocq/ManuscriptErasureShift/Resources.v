(** The scope and shift services used by each recursion site read the same
    six-rule input and write to fixed tables throughout the induction. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticShiftOutputScope ArithmeticShiftScope ArithmeticSuccessorDeductions.
From ManuscriptArithmeticEquations Require AgreementScope.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingProgram ErasureFunctionViews.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptProbeDepth Require DomainScope.
From ManuscriptErasureScope Require Scope Templates.
From ManuscriptSignedShift Require Export Gather RawBuild.
From ManuscriptErasureShift Require DigitRoom.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Definition funded (a:env):=And(setup a)(And(Le(Workspace.price(a 0))(a 4))
 (And(Le(ArithmeticScopeCarrier.scope_limit(a 0))(a 4))(And(Le(ArithmeticTermTowerBounds.iterate 7(a 0))(a 4))
 (Le(ArithmeticShiftEnvelopes.limit(a 6))(a 8))))).
Local Opaque AgreementScope.scope_width setup.
Lemma funded_sub a f:subst_formula f(funded a)=funded(mapped(st f)a).
Proof. unfold funded;cbn [subst_formula];rewrite setup_sub,ArithmeticTermTowerBounds.iterate_subst,ArithmeticScopeCarrier.scope_limit_subst,
 ArithmeticShiftEnvelopes.limit_subst;unfold Workspace.price;rewrite ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Lemma funded_ren a f:rename_formula f(funded a)=funded(mapped(rn f)a).
Proof. change(rename_formula f(funded(mapped(st a)Var))=funded(mapped(rn f)a));rewrite <-funded_sub,ArithmeticFormulaActions.rename_subst_formula,funded_sub;reflexivity. Qed.
Definition base G a (F:derives G(funded a)):=and_left _ _ _ F.
Ltac funds h:=let p:=constr:(and_right _ _ _ h) in first[pick 3 p|let b:=constr:(base _ _ h) in frame b].
Definition digits G a(F:derives G(funded a)):derives G(Le(AgreementScope.scope_width 5)(a 4)).
Proof. eapply transitive;[exact(DigitRoom.room G(a 0))|funds F]. Qed.
Definition source G a n t y(F:derives G(funded a))(c:derives G(ErasureFunctionViews.erases(a 0)(a 1)n t y)):
 derives G(scope(a 4)(a 5)n t).
Proof. pose(B:=base _ _ F);exact(DomainScope.scope G (a 0)(a 1)(a 2)(a 3)(a 4)(a 5)(source_six _ _ B)(source_raw _ _ B)(scope_raw _ _ B)(scope_larger _ _ B)(and_left _ _ _(and_right _ _ _(and_right _ _ _ F)))n t y c). Qed.
Definition erased G a n t y(F:derives G(funded a))(c:derives G(ErasureFunctionViews.erases(a 0)(a 1)n t y)):
 derives G(scope(a 4)(a 5)n y).
Proof. pose(B:=base _ _ F);exact(Scope.scope G (a 0)(a 1)(a 2)(a 3)(a 4)(a 5)(source_six _ _ B)(source_raw _ _ B)(scope_raw _ _ B)(scope_larger _ _ B)(and_left _ _ _(and_right _ _ _ F))(digits _ _ F)n t y c). Qed.
Definition old_mid G a op xs(F:derives G(funded a))(r:derives G(raw(a 2)(a 3)op xs)):derives G(raw(a 4)(a 5)op xs).
Proof. pose(B:=base _ _ F);exact(copy _ _ _ _ _ _ _ (scope_larger _ _ B)(source_raw _ _ B)(scope_raw _ _ B)r). Qed.
Definition old_end G a op xs(F:derives G(funded a))(r:derives G(raw(a 2)(a 3)op xs)):derives G(raw(a 8)(a 9)op xs).
Proof. pose(B:=base _ _ F);exact(copy _ _ _ _ _ _ _ (old_final _ _ B)(source_raw _ _ B)(target_raw _ _ B)r). Qed.
Definition old_shift G a op xs(F:derives G(funded a))(r:derives G(raw(a 2)(a 3)op xs)):derives G(raw(a 6)(a 7)op xs).
Proof. pose(B:=base _ _ F);exact(copy _ _ _ _ _ _ _ (mid_shift _ _ B)(scope_raw _ _ B)(shift_raw _ _ B)(old_mid _ _ _ _ F r)). Qed.
Definition to_end G a op xs(F:derives G(funded a))(r:derives G(raw(a 6)(a 7)op xs)):derives G(raw(a 8)(a 9)op xs).
Proof. pose(B:=base _ _ F);exact(copy _ _ _ _ _ _ _ (target_larger _ _ B)(shift_raw _ _ B)(target_raw _ _ B)r). Qed.
Definition digit G a j(F:derives G(funded a))(small:code_size(encode_nat j)<=5):derives G(Templates.natrow(a 5)(a 4)j).
Proof. exact(AgreementScope.natural_row G 5 _ _ (scope_raw _ _ (base _ _ F))(digits _ _ F)j small). Qed.
Definition shift_digit G a j(F:derives G(funded a))(small:code_size(encode_nat j)<=5):derives G(Templates.natrow(a 7)(a 6)j).
Proof. pose(B:=base _ _ F);exact(copy _ _ _ _ _ _ _ (mid_shift _ _ B)(scope_raw _ _ B)(shift_raw _ _ B)(digit _ _ j F small)). Qed.
