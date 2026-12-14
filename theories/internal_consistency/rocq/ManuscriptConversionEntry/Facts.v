(** Named projections of the physical signed-substitution inputs. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews.
From ManuscriptSignedSubstitution Require Frame Operand.
From ManuscriptDeletionWalk Require Invariant.
From ManuscriptDeletionConversion Require Case CutCodes.
From ManuscriptConversionEntry Require Rows.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Record fields G (p a w:env) C z x y : Type := {
 setup : derives G(Frame.setup(Case.machine p));
 active : derives G(Operand.active(Case.machine p)(w 1)(w 2)z);
 signed : derives G(fact(p 1)(Succ(p 0))Tree[Succ(w 1);a 6;a 9;a 10]);
 operand : derives G(erases(p 14)(p 15)(w 1)(w 5)z);
 old_left : derives G(erases(p 14)(p 15)(Succ(w 1))(a 3)(a 9));
 old_right : derives G(erases(p 14)(p 15)(Succ(w 1))(a 4)(a 10));
 full_left : derives G(Invariant.cut p w(w 5)(a 3)C);
 full_right : derives G(Invariant.cut p w(w 5)(a 4)(w 13));
 small : derives G(Le C(p 20));
 cut_left : derives G(Operand.cut(Case.machine p)(w 2)z(a 9)x);
 cut_right : derives G(Operand.cut(Case.machine p)(w 2)z(a 10)y);
 new_left : derives G(erases(p 14)(p 15)(w 1)C x);
 new_right : derives G(erases(p 14)(p 15)(w 1)(w 13)y)
}.
Arguments setup {_ _ _ _ _ _ _ _} _.
Arguments active {_ _ _ _ _ _ _ _} _.
Arguments signed {_ _ _ _ _ _ _ _} _.
Arguments operand {_ _ _ _ _ _ _ _} _.
Arguments old_left {_ _ _ _ _ _ _ _} _.
Arguments old_right {_ _ _ _ _ _ _ _} _.
Arguments full_left {_ _ _ _ _ _ _ _} _.
Arguments full_right {_ _ _ _ _ _ _ _} _.
Arguments small {_ _ _ _ _ _ _ _} _.
Arguments cut_left {_ _ _ _ _ _ _ _} _.
Arguments cut_right {_ _ _ _ _ _ _ _} _.
Arguments new_left {_ _ _ _ _ _ _ _} _.
Arguments new_right {_ _ _ _ _ _ _ _} _.
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Definition read {G p a w C z x y}(data:derives G(Rows.data p a w C z x y)):fields G p a w C z x y.
Proof.
 pose(base:=and_left _ _ _ data). pose(both:=and_right _ _ _ data).
 pose(l:=and_left _ _ _ both). pose(r:=and_right _ _ _ both).
 constructor;first[part base|part l|part r].
Defined.
