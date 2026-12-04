(** Install the chosen deletion certificate at the classifier and grade of the
    physical caller. Each input equality keeps its own raw and six tables. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPositiveRouting Require HitTyping RoundBudget Settings.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptHitSite Require Physical.
From ManuscriptReachSetup Require Models.
From ManuscriptReachComputation Require Computation.
From ManuscriptOperandWeakening Require Result.
From ManuscriptHitCommon Require Edge.
From ManuscriptPricedDeletion Require Ledger.
From ManuscriptPricedInputs Require Private.
From ManuscriptPricedReturn Require AtApplication Heights Payment.
From ManuscriptPricedPrincipal Require Bill Witness.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation paid e a:= (Bill.height(AtApplication.pool e a)).
Theorem install G e a oh ov F L U N x y cf cu count W R V H Z K c T B
 FW FR FV FH AW AR AV AH b t eb o w eu
 (models:derives G(HitTyping.models e))(fund:derives G(RoundBudget.funding e))
 (hit:HitTyping.site G e a oh ov F L U N x y cf cu count)(src:Models.models G W R V H Z K)
 (child:derives G(CertificateLabels.paired Z K V H(a 0)(a 1)(a 2)c x y T(a 12)))
 (cut:derives G(Computation.cut W R U B T))
 (family:Witness.edge G FW FR FV FH(Succ(a 0)) B(a 6)b t eb)
 (operand:Witness.edge G AW AR AV AH(a 0)(a 8)U o w eu)
 (u:le G U(Q(paid e a)))(ty:le G B(Q(paid e a)))(bc:le G eb(Q(paid e a)))(ac:le G eu(Q(paid e a)))
 (qc:le G c(Q(Ledger.height(paid e a)(paid e a)))):derives G(AtApplication.result e a x y).
Proof.
 pose(orig:=HitTyping.original _ _ _ _ _ _ _ _ _ _ _ _ _ _ hit 3 _ _ eq_refl).
 
 pose(qprice:=transitive _ _ _ _ qc(Double.mono _ _ _(Bill.output G(AtApplication.pool e a)))).
 destruct family as [fm fs bf];destruct operand as [am asix op].
 pose(fpart:=and_right _ _ _ bf);pose(apart:=and_right _ _ _ op).
 eapply(ManuscriptPricedInputs.Private.construct G FW FR FV FH AW AR AV AH W R(e 10)(e 11)(a 0)
  U B T w b(a 8)(a 6)(a 14)o t eb eu(paid e a)_ fm fs am asix(Models.raw src)(Settings.old_raw _ _ models)
  (and_left _ _ _ bf)(and_left _ _ _ fpart)(and_right _ _ _ fpart)(and_left _ _ _ op)(and_left _ _ _ apart)(and_right _ _ _ apart)
  cut orig ac).
 intros J f m P R0 X K0 raw six left right bodies back price;rewrite AtApplication.result_ren.
 pose proof(m _ models)as model1;rewrite HitTyping.models_ren in model1.
 pose proof(m _ fund)as fund1;rewrite Physical.funds_ren in fund1.
 pose(site:=Physical.move G J f e a oh ov F L U N x y cf cu count m hit).
 pose proof(m _ child)as copy;rewrite Result.pair_ren in copy.
 eapply(AtApplication.from_sides J(act f e)(act f a)(rn f oh)(rn f ov)(rn f F)(rn f L)(rn f U)(rn f N)(rn f x)(rn f y)(rn f cf)(rn f cu)(rn f count)
  (rn f W)(rn f R)(rn f V)(rn f H)(rn f Z)(rn f K)(rn f c)(rn f T)P R0 X K0
  (rn f B)(rn f w)(rn f b)(rn f o)(rn f t)(rn f eb)(unary ESym(rn f eu))model1 fund1 site
  (Models.move _ _ _ _ _ _ _ _ _ m src)copy raw six left right bodies back).
 - apply Bill.fields;[exact fund1|exact(HitTyping.original _ _ _ _ _ _ _ _ _ _ _ _ _ _ site 3 _ _ eq_refl)|exact(m _ u)|exact(m _ ty)].
 - exact(Bill.edges J(AtApplication.pool(act f e)(act f a))(rn f eb)(unary ESym(rn f eu))(Heights.unit _ _ _ _)(m _ bc)price).
 - exact(m _ qprice).
Qed.
Print Assumptions install.
