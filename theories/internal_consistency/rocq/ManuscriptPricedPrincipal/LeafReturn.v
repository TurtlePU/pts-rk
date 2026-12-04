(** Return a real sort, index or dependent-product principal body through
    the two signed family and operand equations of a firing application. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticArgumentPruning.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require DegreeProgram.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPositiveRouting Require HitTyping RoundBudget Settings.
From ManuscriptReachSetup Require Models.
From ManuscriptReachRoot Require Layout.
From ManuscriptReachComputation Require Computation.
From ManuscriptPricedDeletion Require Allocated Leaves Rows Ledger.
From ManuscriptPricedLabels Require Outputs Budget.
From ManuscriptHitDelivery Require Install.
From ManuscriptHitSite Require Physical.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptPricedReturn Require AtApplication Heights.
From ManuscriptPricedPrincipal Require Prices Bill Witness Return.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q:=Double.ceiling.
Definition registers (a:env) A i cb b hb B g qu U N x y:=Layout.data(a 0)(a 1)(a 2)A i cb b hb B g qu U N x y Zero.
Theorem derive G e a oh ov F L U N x y cf cu count W R V H Z K A i cb b hb B g qu annotation k tail
 FW FR FV FH AW AR AV AH be te eb o w eu
 (models:derives G(HitTyping.models e))(fund:derives G(RoundBudget.funding e))
 (hit:HitTyping.site G e a oh ov F L U N x y cf cu count)(src:Models.models G W R V H Z K)
 (body:derives G(Computation.old_body V H Z K(registers a A i cb b hb B g qu U N x y)))
 (operand:derives G(Computation.old_operand V H Z K(registers a A i cb b hb B g qu U N x y)))
 (full:derives G(Eq F(TypingProgram.lam A b)))(marks:derives G(Eq L(TypingProgram.lam annotation hb)))
 (grade:derives G(Eq g(a 12)))(shape:derives G(Eq cb(unary(Leaves.tag k)tail)))
 (family:Witness.edge G FW FR FV FH(Succ(a 0)) B(a 6)be te eb)
 (arg:Witness.edge G AW AR AV AH(a 0)(a 8)U o w eu)
 (uk:le G qu(Q(Prices.input(AtApplication.pool e a))))(bk:le G cb(Q(Prices.input(AtApplication.pool e a))))
 (bt:le G B(Q(Prices.input(AtApplication.pool e a))))(bc:le G eb(Q(Prices.input(AtApplication.pool e a))))
 (ac:le G eu(Q(Prices.input(AtApplication.pool e a)))):derives G(AtApplication.result e a x y).
Proof.
 pose(z:=registers a A i cb b hb B g qu U N x y);pose(pool:=AtApplication.pool e a).
 pose(sizes:=Outputs.from_fields G W R V H Z K z(Prices.input pool)(Prices.input pool)src body operand uk bk bt).
 pose(flag:=HitTyping.fired _ _ _ _ _ _ _ _ _ _ _ _ _ _ hit).
 assert(fire:derives G(DegreeProgram.link(e 16)(e 17)(Succ(e 4))(TypingProgram.lam A b)(TypingProgram.lam annotation hb)U N x y(Succ Zero))).
 { eapply(ArithmeticFactTransport.transport _ _ _ _ [Succ(e 4);F;L;U;N;x;y;Succ Zero]);[|exact flag].
   repeat split;first[exact full|exact marks|apply eq_reflexivity|exact tt]. }
 eapply(Allocated.from_link G W R V H Z K(e 18)(e 19)(e 16)(e 17)(Succ(e 4))annotation k z tail
  (Prices.expanded pool)(Prices.expanded pool)_ src body operand(Settings.phy_raw _ _ models)(Settings.phy_pass _ _ models)fire shape sizes).
 intros J f m p T S q receipt;rewrite AtApplication.result_ren.
 pose proof(m _ models)as model1;rewrite HitTyping.models_ren in model1.
 pose proof(m _ fund)as fund1;rewrite Physical.funds_ren in fund1.
 pose(site:=Physical.move G J f e a oh ov F L U N x y cf cu count m hit).
 destruct receipt as [dst pair cls table trace price xb yb type_size].
 pose(fm:=Witness.move _ _ _ _ _ _ _ _ _ _ _ _ _ m family).
 pose(am:=Witness.move _ _ _ _ _ _ _ _ _ _ _ _ _ m arg).
 pose(eq:=symmetry J _ _ (m _ grade)).
 pose(child:=ManuscriptHitDelivery.Install.regrade J(p 16)(p 17)(p 14)(p 15)(rn f(a 0))(rn f(a 1))(rn f(a 2))q
  (rn f x)(rn f y)T(rn f g)(rn f(a 12))eq pair).
 eapply(Return.install J(act f e)(act f a)(rn f oh)(rn f ov)(rn f F)(rn f L)(rn f U)(rn f N)(rn f x)(rn f y)(rn f cf)(rn f cu)(rn f count)
  (p 12)(p 13)(p 14)(p 15)(p 16)(p 17)q T(rn f B)_ _ _ _ _ _ _ _(rn f be)(rn f te)(rn f eb)(rn f o)(rn f w)(rn f eu)
  model1 fund1 site dst child cls fm am).
 - pose(full_paid:=Ledger.operand_full _ _ _ _ sizes).
   eapply transitive;[exact(m _ full_paid)|apply Double.mono,Prices.room,Heights.unit].
 - eapply transitive;[exact(m _ bt)|exact(Double.mono _ _ _(Heights.grow J 40 48 (AtApplication.pool(act f e)(act f a)) ltac:(lia)))].
 - eapply transitive;[exact(m _ bc)|exact(Double.mono _ _ _(Heights.grow J 40 48 (AtApplication.pool(act f e)(act f a)) ltac:(lia)))].
 - eapply transitive;[exact(m _ ac)|exact(Double.mono _ _ _(Heights.grow J 40 48 (AtApplication.pool(act f e)(act f a)) ltac:(lia)))].
 - apply Prices.key;[apply Heights.unit|exact price].
Qed.
Print Assumptions derive.
