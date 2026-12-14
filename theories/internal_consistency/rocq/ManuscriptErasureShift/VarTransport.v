(** The new variable code and its actual numerical index come from inversion
    of the original Shift. Its new guard follows from the shifted raw scope. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticShiftIndexView ArithmeticShiftIndexViewSyntax ArithmeticShiftOutputScope
 ArithmeticShiftFunctionality ArithmeticScopeViews ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticCallArguments ArithmeticSourceModelWitnesses.
From ManuscriptArithmeticTyping Require Import TypingProgram ErasureFunctionViews.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptErasureScope Require Six.
From ManuscriptErasureShift Require Export Resources.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Theorem transport G a n k c i u v(F:derives G(funded a))(K:derives G(Le k n))
 (C:derives G(erases(a 0)(a 1)n(var c)(var c)))(num:derives G(ShiftFrame.raw(a 2)(a 3)Natural[c;i]))
 (L:derives G(graph(a 6)(a 7)k(var c)u))(R:derives G(graph(a 6)(a 7)k(var c)v)):
 derives G(erases(a 10)(a 11)(Succ n)u v).
Proof.
 pose(B:=base _ _ F);pose(M:=shift_raw _ _ B);pose(N:=old_shift _ _ _ _ F num).
 pose(equal:=ArithmeticShiftFunctionality.shift_unique _ _ _ _ _ _ _ M L R).
 pose(scope:=ArithmeticShiftOutputScope.output_scope _ _ _ _ _ _ _ _ _ (scope_raw _ _ B)M (shift_room _ _ B)K(source _ _ _ _ _ F C)L).
 pose(view:=ArithmeticShiftIndexView.variable_view _ _ _ _ _ _ _ M N L).
 unfold ArithmeticShiftIndexViewSyntax.result in view;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact view].
 match goal with |-derives (?A::?ctx) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G (a 6) A);pose(fields:=here ctx A)end.
 unfold ArithmeticQuantifierBlocks.raise;rewrite erases_ren.
 pose proof(m _ F)as f;rewrite funded_ren in f.
 pose proof(m _ scope)as sc;rewrite fact_rename in sc.
 pose(h:=and_left _ _ _ fields);pose(nr:=and_left _ _ _ (and_right _ _ _ fields)).
 match type of nr with derives ?J _=>assert(scoped:derives J (ShiftFrame.scope(rn(fun j=>2+j)(a 6))(rn(fun j=>2+j)(a 7))(Succ(rn(fun j=>2+j)n))(var(Var 1))))end.
 { eapply ArithmeticCheckerFacts.two_equal;[apply eq_reflexivity|exact h|exact sc]. }
 pose(b:=base _ _ f);pose(guard:=ArithmeticScopeViews.variable_bound _ _ _ _ _ _ (shift_raw _ _ b)scoped nr).
 eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|exact(ArithmeticEquality.symmetry _ _ _ h)|
 exact(ArithmeticEquality.transitivity _ _ _ _ (ArithmeticEquality.symmetry _ _ _ h)(m _ equal))|].
 eapply(Six.variable _ _ _ _ _ _ _ (Var 1)(Var 0)(target_six _ _ b));[|exact(six_room _ _ b)|exact(to_end _ _ _ _ f nr)|exact guard].
 intros [|[|[|j]]];first[exact(field _ _ _ _ _ 0 scoped)|exact(field _ _ _ _ _ 0 nr)|exact(field _ _ _ _ _ 1 nr)|destruct j;apply zero].
Qed.
Print Assumptions transport.
