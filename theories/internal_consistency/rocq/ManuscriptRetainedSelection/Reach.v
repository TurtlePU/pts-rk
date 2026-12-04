(** Recover the product guard from the current reachable operand. The old
    width controls scratch for the family cut; it does not enter the trace. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticArgumentPruning ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptDeletionWalk Require Import Invariant Services.
From ManuscriptDeletionWalk Require Abstraction.
From ManuscriptDeletionConversion Require Bank.
From ManuscriptDeletionJoint Require Six.
From ManuscriptDeletionReach Require Request.
From ManuscriptReachOperand Require Guard.
From ManuscriptReachInduction Require State.
From ManuscriptReachPrice Require Guard.
From ManuscriptPricedCuts Require Cut.
From ManuscriptPricedDeletion Require Pick SmallTable Leaves.
From ManuscriptRetainedSelection Require Selection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q:=Double.ceiling.
Local Opaque ArithmeticTermTowerBounds.iterate.
Lemma cut_price G v:le G(Q(Double.score(it 32 v)(it 32 v)))(it 108 v).
Proof.
 pose(b:=it 32 v). pose proof(ArithmeticTermTowerBounds.expression_bound (Q(Double.score(Var 0)(Var 0)))G(fun _=>b)b(fun _=>reflexive _ _)) as fee.
 eapply transitive;[exact fee|]. unfold b;rewrite <-ArithmeticTermTowerBounds.iterate_add.
 apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
Qed.
Lemma guard_room G p x w (fixed0:derives G(fixed p))(widths:derives G(Six.widths p))
 (typing:derives G(TypingInduction.judgment p x))(req:derives G(request p x w))
 (reached:derives G(Request.test State.formula p x w)):
 let bound:=it 108(p 30) in (le G(w 1)bound*le G(w 11)bound*le G(it 512 bound)(p 12))%type.
Proof.
 rewrite State.literal in reached.
 pose(m:=p 30);pose(b:=it 32 m);pose(fee:=and_left _ _ _ widths).
 pose(old:=and_left _ _ _ fee);pose(raw:=model_at(raw_banks _ p fixed0)10 ltac:(cbn;tauto)).
 pose(active:=ManuscriptReachPrice.Guard.small _ _ _ _ _ (and_right _ _ _ reached)).
 pose(depth:=and_left _ _ _(and_right _ _ _ req)).
 pose(nfit:=ArithmeticCallBounds.forget_successor _ (w 1) _ (left_equality _ _ _ _ depth(Workspace.field _ _ _ _ _ 0 typing))).
 pose(source:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 4 typing)old).
 assert(c:derives G(cut p w(w 5)(x 4)(w 11)))by(exact(and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ req)))))))).
 pose(grow:=ArithmeticTermTowerBounds.increasing 2 G b).
 split;[split|].
 - exact(transitive _ _ _ _ nfit(transitive _ _ _ _ old(ArithmeticTermTowerBounds.increasing 108 G m))).
 - eapply transitive;[|apply cut_price]. eapply(Cut.accepted _ _ _ _ _ _ _ b b raw c).
   + exact(transitive _ _ _ _ active grow).
   + exact(transitive _ _ _ _ source(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 32 _ _)grow)).
 - rewrite <-ArithmeticTermTowerBounds.iterate_add;eapply transitive with(t:=it 1280(p 30));[apply ArithmeticTermTowerBounds.height_monotone;lia|exact(and_right _ _ _ fee)].
Qed.
Theorem select G p x w k tail B F X S d h
 (env:derives G(fixed p))(old:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1)))
 (typing:derives G(TypingInduction.judgment p x))(req:derives G(request p x w))(zero:derives G(Eq(w 0)Zero))
 (visible:forall i,i<14->i<>9->le G(w i)(p 25))(shape:derives G(Eq(x 0)(unary(Leaves.tag k)tail)))
 (ready:derives G(Bank.ready p))(widths:derives G(Six.widths p))(reached:derives G(Request.test State.formula p x w))
 (s:le G(w 11)B)(l:le G(w 12)B)(t:le G(w 13)B)(small:le G F(p 21))
 (budget:SmallTable.budget G F X S B(w 9)(x 0)d h):derives G(Selection.selected p x w B F X S).
Proof.
 destruct(guard_room _ _ _ _ env widths typing req reached)as [[depth full]fee].
 rewrite State.literal in reached.
 eapply(ManuscriptReachOperand.Guard.use G p x w _ ready(and_left _ _ _ reached));intros J f m z [[code op]erased].
 rewrite Selection.selected_ren. pose proof(m _ env)as fixed1;rewrite Abstraction.fixed_ren in fixed1.
 pose proof(m _ old)as model1;rewrite TypingViews.model_ren in model1.
 pose proof(m _ req)as rq;rewrite request_ren in rq.
 pose proof(m _ typing)as tp;unfold TypingInduction.judgment in tp;rewrite fact_rename in tp.
 pose proof(m _ shape)as key;cbn [rename_formula]in key;rewrite ArithmeticArgumentPruning.unary_rename in key.
 pose proof(m _ fee)as paid;cbn[rename_formula]in paid;rewrite ArithmeticTermTowerBounds.iterate_rename in paid.
 assert(fields:Selection.product k J(act f p)(act f w)(rn f(it 108(p 30)))z).
 { destruct k;[exact tt|exact tt|exact(code,m _ depth,m _ full,paid)]. }
 eapply(Selection.at_request J(act f p)(act f x)(act f w)k(rn f tail)(rn f B)(rn f F)(rn f X)(rn f S)(rn f d)(rn f h)(rn f(it 108(p 30)))z
 fixed1 model1 tp rq(m _ zero)(fun i hi ex=>m _ (visible i hi ex))key fields (m _ s)(m _ l)(m _ t)(m _ small)(Pick.move _ _ _ _ _ _ _ _ _ _ _ m budget)).
Qed.
Print Assumptions guard_room.
Print Assumptions select.
