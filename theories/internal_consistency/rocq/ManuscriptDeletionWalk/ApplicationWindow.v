(** Compare the local application bill with the physical receiving widths.
    These four caps are on syntax or depth, independently of the size of
    either processed child certificate. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptRoundPropagation Require Room.
From ManuscriptDeletionWalk Require Import ApplicationPremises.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition banks(p:env)v:=And(Eq(p 20)(it 1088 v))(And(Le(Room.raw v)(p 12))(And(Le(p 14)(Room.six v))(Le(Room.marks v)(p 16)))).
Definition inputs(a w:env)v:=let cap:=it 1008 v in And(Le(a 0)cap)(And(Le(old_type a)cap)(And(Le(a 8)cap)(Le(w 5)cap))).
Lemma payload G a w v (bound:derives G(inputs a w v)):derives G(Le(base a w)(it 1012 v)).
Proof.
 pose(x:=and_left _ _ _ bound);pose(y:=and_left _ _ _(and_right _ _ _ bound)).
 pose(z:=and_left _ _ _(and_right _ _ _(and_right _ _ _ bound)));pose(u:=and_right _ _ _(and_right _ _ _(and_right _ _ _ bound))).
 change(derives G(Le(base a w)(it(2+(2+1008))v)));rewrite !ArithmeticTermTowerBounds.iterate_add.
 exact(ArithmeticTermTowerBounds.sum_bound _ _ _ _ (ArithmeticTermTowerBounds.sum_bound _ _ _ _ x y)(ArithmeticTermTowerBounds.sum_bound _ _ _ _ z u)).
Qed.
Theorem sufficient G p a w v (W:derives G(banks p v))(data:derives G(inputs a w v)):derives G(price p a w).
Proof.
 pose(eq:=and_left _ _ _ W);pose(raw:=and_left _ _ _(and_right _ _ _ W)).
 pose(six:=and_left _ _ _(and_right _ _ _(and_right _ _ _ W)));pose(marks:=and_right _ _ _(and_right _ _ _(and_right _ _ _ W))).
 pose(down:=left_equality _ _ _ _ eq(reflexive G(p 20)));pose(up:=right_equality _ _ _ _ eq(reflexive G(p 20))).
 apply and_intro.
 - eapply transitive;[|exact down].
   change(derives G(Le(it 74(it 2(base a w)))(it(74+(2+1012))v)));rewrite !ArithmeticTermTowerBounds.iterate_add.
   exact(ArithmeticTermTowerBounds.monotone 74 _ _ _(ArithmeticTermTowerBounds.monotone 2 _ _ _(payload _ _ _ _ data))).
 - apply and_intro.
   + eapply transitive;[exact(ArithmeticTermTowerBounds.monotone 153 _ _ _ up)|].
     eapply transitive;[|exact raw];rewrite <-ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.height_monotone;lia.
   + eapply transitive;[exact six|];eapply transitive;[|exact marks];apply ArithmeticTermTowerBounds.height_monotone;lia.
Qed.
Print Assumptions sufficient.

From PTSrk.SelfConsistency Require Import ArithmeticFormulaActions.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptDeletionWalk Require Import Invariant Rules Services ApplicationData.
From ManuscriptDeletionWalk Require Application ApplicationRule.
(** The depth, argument and full dependent classifier can be read directly
    from the actual earlier typing rows, including a converted operator. *)
Lemma earlier_inputs G p a w v
 (op:derives G(TypingInduction.judgment p(child true a)))(arg:derives G(TypingInduction.judgment p(child false a)))
 (old:derives G(Le(p 0)(it 1008 v)))(active:derives G(Le(w 5)(it 1008 v))):derives G(ApplicationWindow.inputs a w v).
Proof.
 exact(and_intro _ _ _ (transitive _ _ _ _(Workspace.field _ _ _ _ _ 0 op)old)
 (and_intro _ _ _ (transitive _ _ _ _(Workspace.field _ _ _ _ _ 5 op)old)
 (and_intro _ _ _ (transitive _ _ _ _(Workspace.field _ _ _ _ _ 4 arg)old)active))).
Qed.
Definition support(p:env):=And(banks p(p 30))(Le(p 0)(it 1008(p 30))).
Lemma support_sub p:subst_formula p(support Var)=support p.
Proof. unfold support,banks,Room.raw,Room.six,Room.marks;cbn[subst_formula subst_term];rewrite !ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Definition active S:=forall G p a w,derives G(subst_formula p S)->derives G(support p)->derives G(fixed p)->
 derives G(Application.parent p a w)->derives G(Le(w 5)(it 1008(p 30))).
Theorem deduct S (bounded_operand:active S):branch(And(fixed Var)(And(support Var)S))TypingProgram.elim_app.
Proof.
 apply ApplicationRule.deduct;intros G p a w env fix0 parent head op arg.
 change(derives G(And(subst_formula p(support Var))(subst_formula p S)))in env.
 pose proof(and_left _ _ _ env)as W;rewrite support_sub in W.
 apply(sufficient G p a w(p 30)(and_left _ _ _ W)).
 exact(earlier_inputs _ _ _ _ _ op arg(and_right _ _ _ W)(bounded_operand G p a w (and_right _ _ _ env)W fix0 parent)).
Qed.
Print Assumptions deduct.
