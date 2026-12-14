(** Install the operand donor once. The expenditure at slots 21 and 22 is
    funded by the extra reserve that was included in the old compact width. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingProgram GradeInduction.
From ManuscriptDeletionWalk Require Invariant Services.
From ManuscriptDeletionJoint Require Six.
From ManuscriptDeletionConversion Require Bank.
From ManuscriptDeletionReach Require Request.
From ManuscriptCompactHit Require Prepared.
From ManuscriptReachSetup Require Models Standalone.
From ManuscriptReachRoot Require Layout Test Entry.
From ManuscriptReachInduction Require State.
From ManuscriptReachPrice Require Geometry.
From ManuscriptReachComputation Require Computation.
From ManuscriptReachDeletion Require Contract.
From ManuscriptReachOperand Require Standalone Root.
From ManuscriptRetainedRoot Require Bank Coordinates.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped(rn f)).
Local Abbreviation le G n m := (derives G(Le n m)).
Local Opaque ArithmeticTermTowerBounds.iterate.
Definition ambient := Six.setup(Geometry.frame Var).
Record data G (p a:env) F : Type := Data {
 funds : derives G(subst_formula p ambient);
 fixed : derives G(Services.fixed p);
 old : derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1));
 typing : derives G(TypingInduction.judgment p(Layout.coords a));
 request : derives G(Coordinates.service p(Layout.coords a)(Layout.request p a));
 fits : forall i,i<16->le G(Layout.request p a i)(p 25);
 trace_room : le G F(p 21); typing_room : le G F(p 22);
 receiver : Models.receiver G p; cut : derives G(Layout.cut p(a 11)(a 8)(a 15))
}.
Theorem start G p a F Z (site:Bank.site G p a F)
 (go:forall J f,TypingViews.moves G J f->forall b,data J b(act f a)(rn f F)->derives J(rename_formula f Z)):derives G Z.
Proof.
 destruct site as [tables layout geom dst body operand cs arg family fee deep full].
 pose(window:=ManuscriptReachSetup.Standalone.credit_width _ layout).
 assert(r21:le G F(p 21)).
 { rewrite window,(ManuscriptReachSetup.Standalone.payload _ layout);eapply transitive;[exact fee|].
   eapply transitive;[exact(and_left _ _ _ geom)|apply ArithmeticTermTowerBounds.increasing]. }
 pose(fix0:=Prepared.fixed _ _ _ tables).
 pose(r22:=transitive _ _ _ _ r21(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 32 G(p 21))
   (Services.receiver _ p 8 _ eq_refl fix0))).
 eapply(ManuscriptReachOperand.Standalone.start G p _ _ _ _ _ _ _ _ _ tables arg).
 intros J f mv P K;cbv zeta;intros installed held.
 pose(b:=Root.install(act f p)P K);pose(v:=act f a).
 pose proof(mv _ geom)as frame;rewrite Geometry.frame_ren in frame.
 pose proof(mv _ body)as body';rewrite Contract.body_ren in body'.
 pose proof(mv _ operand)as op;rewrite Contract.operand_ren in op.
 pose proof(mv _ cs)as rows;rewrite Computation.old_cuts_ren in rows.
 pose proof(mv _ arg)as operand';unfold Entry.old_operand,GradeInduction.typed in operand';rewrite fact_rename in operand'.
 assert(win:le G(p 20)(p 21))by(rewrite window;apply reflexive).
 pose(window':=mv _ win).
 pose(chk:=Entry.from_compact J b _ v installed window' body' operand' op
  (and_left _ _ _ rows)(and_left _ _ _(and_right _ _ _ rows))(and_right _ _ _(and_right _ _ _ rows))).
 apply(go J f mv b);constructor.
 - unfold ambient,Six.setup;cbn [subst_formula];rewrite ManuscriptDeletionConversion.Bank.ready_sub,Six.widths_sub,Geometry.frame_sub.
   exact(and_intro _ _ _ (Prepared.ready _ _ _ installed)(and_intro _ _ _ (Prepared.widths _ _ _ installed)frame)).
 - exact(Prepared.fixed _ _ _ installed).
 - exact(Prepared.old_six _ _ _ installed).
 - exact(Test.judgment _ _ _ chk).
 - apply and_intro;[exact(Test.request_inputs _ _ _ chk)|rewrite State.literal].
   exact(and_intro _ _ _ held(Test.price _ _ _ chk)).
 - exact(Test.fits _ _ _ chk).
 - exact(mv _ r21).
 - exact(mv _ r22).
 - exact(Models.move _ _ _ _ _ _ _ _ _ mv dst).
 - pose proof(mv _ family)as bill;unfold Layout.cut in bill;rewrite fact_rename in bill;exact bill.
Qed.
Print Assumptions start.
