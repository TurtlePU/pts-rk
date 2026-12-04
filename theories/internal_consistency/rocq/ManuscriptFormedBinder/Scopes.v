(** Recover the scope of the full operand and the dependent codomain from
    the two six-rule child certificates at the original application. *)
From Stdlib Require Import List.
From ManuscriptSourceWrites Require ApplicationWrite.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptArithmeticPass Require PassFunding Workspace.
From ManuscriptDeletionWalk Require ApplicationScope.
From ManuscriptObservationCost Require Import BoundedWalk.
From AgreementIntegration Require AgreementProductView.
From PTSrk.SelfConsistency Require Import ArithmeticScopeViews ArithmeticExistingRawSubstitution ArithmeticTermTowerBounds
  ArithmeticProjectedInputPrice ArithmeticSubstitutionModelRecovery ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R op xs := (fact R (Succ W) op xs).
Local Abbreviation raw W R := (model W R (Succ W)).
Local Abbreviation syntax := ArithmeticSubstitutionModelRecovery.syntax_limit.
Local Abbreviation rn := rename_term.

Theorem in_receiver G Q O S H L K (a:env) hf hu M P
 (source:derives G(raw Q O))(six:derives G(TypingProgram.model S O(Succ Q)H))
 (operator:derives G(ApplicationWrite.fn L K S H a hf))
 (operand:derives G(ApplicationWrite.arg L K S H a hu))
 (dst:derives G(raw M P))(room:derives G(Le(syntax S)M)):
 derives G(And(row M P Scope[a 0;a 8])(row M P Scope[Succ(a 0);a 6])).
Proof.
 pose(fn:=and_left _ _ _ operator). pose(arg:=and_left _ _ _ operand).
 pose(nfit:=Workspace.field _ _ _ _ _ 0 arg).
 pose(ufit:=Workspace.field _ _ _ _ _ 4 arg).
 pose(pfit:=Workspace.field _ _ _ _ _ 5 fn).
 pose(us:=ApplicationScope.recover G false S H Q O M P S _ _ _ _ _ _ _ source six arg dst room nfit ufit).
 pose(ps:=ApplicationScope.recover G true S H Q O M P S _ _ _ _ _ _ _ source six fn dst room nfit pfit).
 pose(parts:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.PiNode M P(a 0)_ (a 6)dst ps).
 exact(and_intro _ _ _ us(and_right _ _ _ parts)).
Qed.

Theorem cut G Q O S H L K (a:env) hf hu W R
 (source:derives G(raw Q O))(six:derives G(TypingProgram.model S O(Succ Q)H))
 (operator:derives G(ApplicationWrite.fn L K S H a hf))
 (operand:derives G(ApplicationWrite.arg L K S H a hu))
 (dst:derives G(raw W R))(room:derives G(Le(ArithmeticTermTowerBounds.iterate 153 S)W)):
 derives G(ArithmeticExistingRawSubstitution.result W R Zero(a 8)(a 6)).
Proof.
 eapply(PassFunding.open_original G(syntax S));intros J f move P bank bound.
 rewrite ArithmeticExistingRawSubstitution.result_rename.
 pose proof(move _ source)as src;rewrite model_rename in src.
 pose proof(move _ six)as old;rewrite TypingViews.model_ren in old.
 pose proof(move _ dst)as target;rewrite model_rename in target.
 pose proof(move _ operator)as fn;unfold ApplicationWrite.fn in fn;
 rewrite ApplicationWrite.paired_ren,AgreementProductView.product_ren in fn.
 pose proof(move _ operand)as arg;unfold ApplicationWrite.arg in arg;rewrite ApplicationWrite.paired_ren in arg.
 rewrite ArithmeticSubstitutionModelRecovery.syntax_limit_rename in bank.
 pose(both:=in_receiver J _ _ _ _ (rn f L)(rn f K)(act f a)(rn f hf)(rn f hu)_ P src old fn arg bank(reflexive _ _)).
 eapply ArithmeticExistingRawSubstitution.construct;[exact bank|exact target| |exact(and_left _ _ _ both)|exact(and_right _ _ _ both)|apply zero].
 pose proof(move _ room)as fee;cbn [rename_formula]in fee;rewrite ArithmeticTermTowerBounds.iterate_rename in fee.
 exact(transitive _ _ _ _ (ArithmeticProjectedInputPrice.raw_cost J (rn f S)(rn f S)(reflexive _ _))fee).
Qed.
Print Assumptions in_receiver.
Print Assumptions cut.
