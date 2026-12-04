(** Keep the selected proof key when another calculation supplies
    the erasures of either endpoint of the same full terms. *)
From ManuscriptHitCommon Require Edge.
From ManuscriptHitFamilies Require Cuts.
From ManuscriptSourceSix Require Import SignedRows.
From ManuscriptArithmeticTyping Require Import ErasureFunction ErasureFunctionViews.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptPassPreservation Require EquationStorage.
From PTSrk.SelfConsistency Require Import ArithmeticCallArguments.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation raw W R := (model W R(Succ W)).
Local Abbreviation six V H W R := (TypingProgram.model V R(Succ W)H).

Theorem selected G V H W R n s t l r l' r' e
 (old:derives G(raw W R))(joint:derives G(six V H W R))
 (original:derives G(Edge.rows V H n s t l r e))
 (left:derives G(erases V H n s l'))(right:derives G(erases V H n t r')):
 derives G(Edge.tree V H n e l' r').
Proof.
 pose(rem:=and_right _ _ _ original).
 eapply ArithmeticCallArguments.four_equal; [apply eq_reflexivity|apply eq_reflexivity|
   exact(ErasureFunction.unique _ _ _ _ _ _ _ _ _ _ joint old(and_left _ _ _ original)left)|
   exact(ErasureFunction.unique _ _ _ _ _ _ _ _ _ _ joint old(and_left _ _ _ rem)right)|exact(and_right _ _ _ rem)].
Qed.

Lemma reverse G S H V K W R n e l r z
 (joint:derives G(six V K W R))(space:derives G(Le(Workspace.price z)V))(source_width:derives G(Le S z))
 (old:derives G(Edge.tree S H n e l r))(copied:derives G(Edge.tree V K n e l r)):
 derives G(Edge.tree V K n(unary ESym e)r l).
Proof.
 pose(a:=SignedRows.regs[n;e;l;r]).
 assert(fit:Workspace.small G a z).
 { intros [|[|[|[|j]]]];cbn [a SignedRows.regs nth];
   first[exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 old)source_width)|
   exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 old)source_width)|
   exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 2 old)source_width)|
   exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 3 old)source_width)|destruct j;apply zero]. }
 exact(fst(EquationStorage.store G V R(Succ W)K z EquationProgram.sym a joint fit space
  (and_intro _ _ _ copied(eq_reflexivity _ _))(eq_reflexivity _ _))).
Qed.

(** The two cut packages may use four independently selected erasures.
    Align a signed row in each direction accepted by FromSides.install. *)
Theorem on_sides G V H W R n u B T w b v D Y o d u' b' v' d' e p
 (old:derives G(raw W R))(joint:derives G(six V H W R))
 (left:derives G(Cuts.side V H W R n u B T w b))(right:derives G(Cuts.side V H W R n v D Y o d))
 (body:derives G(Edge.rows V H(Succ n)B D b' d' e))
 (back:derives G(Edge.rows V H n u v u' v' p)):
 derives G(And(Edge.tree V H(Succ n)e b d)(Edge.tree V H n p w o)).
Proof.
 apply and_intro.
 - exact(selected _ _ _ _ _ _ _ _ _ _ _ _ _ old joint body
    (and_left _ _ _(and_right _ _ _ left))(and_left _ _ _(and_right _ _ _ right))).
 - exact(selected _ _ _ _ _ _ _ _ _ _ _ _ _ old joint back (and_left _ _ _ left)(and_left _ _ _ right)).
Qed.
Print Assumptions on_sides.
