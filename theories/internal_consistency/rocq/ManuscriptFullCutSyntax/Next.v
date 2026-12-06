(** Reconstruct two consecutive offsets together. Their coherence supplies
    the original one-step Shift on exactly the two active full operands. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftCoherence ArithmeticOffsetShiftCoherenceSetup
 ArithmeticOffsetShiftBridge ArithmeticOffsetShiftTotality ArithmeticOffsetShiftEnvelopes ArithmeticOffsetShiftProgram
 ArithmeticInterchangeCarrier ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses ArithmeticCallBounds ArithmeticCallArguments
 ArithmeticEquality ArithmeticFormulaActions ArithmeticSubstitutionComposition ArithmeticAdditionCancellation ArithmeticBoundedQuantifierBlocks.
From ManuscriptFullCutSyntax Require Bank Active Donor.
From ManuscriptCutOffset Require Mixed.
From ManuscriptShiftNodes Require Space.
From ManuscriptShiftSyntax Require Recover.
From ManuscriptFundedBoard Require Board.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw V R:=(model V R(Succ V)).
Local Abbreviation row V R:=(fact R(Succ V)).
Local Abbreviation graph Q S U K:=(ArithmeticOffsetShiftProgram.model U S(Succ Q)K(Succ U)).
Local Abbreviation edge U K k s t:=(ArithmeticOffsetShiftProgram.fact K(Succ U)Zero k s t).
Local Abbreviation params:=ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters.

Definition point U K X P k root active next:=
 And(edge U K(Succ k)root next)(Bank.lift X P active next).
Definition packet Q U K X P k root active:=BEx Q
 (point(sh U)(sh K)(sh X)(sh P)(sh k)(sh root)(sh active)(Var 0)).
Lemma point_sub U K X P k root active next a:
 subst_formula a(point U K X P k root active next)=point(subst_term a U)(subst_term a K)(subst_term a X)(subst_term a P)
 (subst_term a k)(subst_term a root)(subst_term a active)(subst_term a next).
Proof. unfold point,Bank.lift;cbn [subst_formula];rewrite ArithmeticOffsetShiftProgram.fact_subst,fact_subst;reflexivity. Qed.
Lemma packet_ren Q U K X P k root active f:rename_formula f(packet Q U K X P k root active)=
 packet(rn f Q)(rn f U)(rn f K)(rn f X)(rn f P)(rn f k)(rn f root)(rn f active).
Proof. unfold packet,BEx,point,Bank.lift;cbn [rename_formula];rewrite ArithmeticOffsetShiftProgram.fact_rename,fact_rename;
 cbn [map rename_term lift_rename];rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma put G Q U K X P k root active next (fit:le G next Q)(offset:derives G(edge U K(Succ k)root next))
 (step:derives G(Bank.lift X P active next)):derives G(packet Q U K X P k root active).
Proof. apply(ex_intro _ _ next);unfold inst;cbn [subst_formula];rewrite point_sub;
 cbn [subst_term replace_zero];rewrite !ArithmeticEquality.instantiate_shift_term;exact(and_intro _ _ _ fit(and_intro _ _ _ offset step)). Qed.

Theorem prior G V R I O L Q S U K X P n k root active
 (src:derives G(raw V R))(mid:derives G(raw I O))(off:derives G(graph I O I L))
 (replay:derives G(raw Q S))(arrivals:derives G(graph Q S U K))(dst:derives G(raw X P))
 (images:le G(Recover.images V)I)(completion:le G(ArithmeticInterchangeCarrier.limit I)X)
 (amount:le G k V)(scope:derives G(row V R Scope[n;root]))(actual:derives G(Active.raised U K k root active)):
 derives G(edge I L k root active).
Proof.
 pose(C:=params I X O L P).
 assert(ok:derives G(ArithmeticOffsetShiftCoherenceSetup.conditions C))by
   exact(and_intro _ _ _ mid(and_intro _ _ _ off(and_intro _ _ _ dst completion))).
 eapply or_elim;[exact actual| |].
 - pose(zero_row:=ArithmeticOffsetShiftBridge.zero_fact G C V R n Zero root ok src images(zero _ _)scope).
   pose(h:=here G(And(Eq k Zero)(Eq root active))).
   exact(ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)
    (ArithmeticEquality.symmetry _ _ _(and_left _ _ _ h))(eq_reflexivity _ _)(and_right _ _ _ h)(under _ _ _ zero_row)).
 - exact(and_left _ _ _(Recover.compact _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (under _ _ _ src)(under _ _ _ replay)
    (under _ _ _ arrivals)(under _ _ _ mid)(under _ _ _ off)(under _ _ _ images)(under _ _ _ amount)
    (zero _ _)(under _ _ _ scope)(here _ _))).
Qed.

Theorem at_tables G V R I O L Q S U K X P n k root active
 (src:derives G(raw V R))(mid:derives G(raw I O))(off:derives G(graph I O I L))
 (replay:derives G(raw Q S))(arrivals:derives G(graph Q S U K))(dst:derives G(raw X P))
 (images:le G(Recover.images V)I)(completion:le G(ArithmeticInterchangeCarrier.limit I)X)
 (iq:le G I Q)(iu:le G I U)(amount:le G(Succ k)V)
 (scope:derives G(row V R Scope[n;root]))(actual:derives G(Active.raised U K k root active)):
 derives G(packet Q U K X P k root active).
Proof.
 pose(C:=params I X O L P).
 assert(ok:derives G(ArithmeticOffsetShiftCoherenceSetup.conditions C))by
   exact(and_intro _ _ _ mid(and_intro _ _ _ off(and_intro _ _ _ dst completion))).
 pose(old:=prior _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ src mid off replay arrivals dst images completion
   (ArithmeticCallBounds.forget_successor _ _ _ amount)scope actual).
 eapply ex_elim;[exact(ArithmeticOffsetShiftTotality.shift_total G V R I O L(Succ k)n Zero root src mid off images amount(zero _ _)scope)|].
 match goal with |-derives (?T :: ?J) _ => pose(m:=ArithmeticSourceModelWitnesses.under_binder G T);
   pose(new:=and_right _ _ _(and_right _ _ _(here J T)))end.
 unfold shift_formula;rewrite packet_ren.
 pose proof(m _ ok)as ok';rewrite ArithmeticOffsetShiftCoherenceSetup.conditions_rename in ok'.
 pose proof(m _ old)as pr;rewrite ArithmeticOffsetShiftProgram.fact_rename in pr.
 pose(step:=ArithmeticOffsetShiftCoherence.adjacent _ (params(sh I)(sh X)(sh O)(sh L)(sh P)) Zero(sh k)(sh root)(sh active)(Var 0)ok' pr new).
 pose proof(m _ mid)as mid';pose proof(m _ replay)as replay';rewrite model_rename in mid',replay'.
 pose proof(m _ off)as off';pose proof(m _ arrivals)as arrivals';rewrite ArithmeticOffsetShiftProgram.model_rename in off',arrivals'.
 pose(copied:=Mixed.copy _ _ _ _ _ _ _ _ _ Zero(Succ(sh k))(sh root)(Var 0)
   mid' off' replay' arrivals'(m _ iq)(m _ iu)new).
 exact(put _ _ _ _ _ _ _ _ _ _ (transitive _ _ _ _(Workspace.field _ _ _ _ [Zero;Succ(sh k);sh root;Var 0] 3 new)(m _ iq))copied step).
Qed.
Print Assumptions at_tables.
