(** Prepare the two independently reconstructed children for principal
    inversion. Their shared raw checker also carries the literal firing
    link and both numerical grades of the caller's product. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticSuccessorDeductions ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptRoundPropagation Require Bank Room.
From ManuscriptArithmeticPass Require DegreeProgram.
From ManuscriptPositiveRouting Require HitTyping RoundBudget Settings.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptOperandWeakening Require Install.
From ManuscriptCompactEntry Require Endpoint.
From ManuscriptCompactHit Require Children.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G x y:=(derives G(Le x y)).
Definition evidence B R H K P (a:env) degree F L U N x y ofn oarg:=
 And(DegreeProgram.link B P degree F L U N x y(Succ Zero))
 (And(fact R(Succ B)Natural[a 3;a 11])(And(fact R(Succ B)Natural[a 4;a 12])
 (And(CertificateLabels.paired B K B H(a 0)(a 1)(a 2)ofn F L(HitTyping.product a)(a 13))
     (CertificateLabels.paired B K B H(a 0)(a 1)(a 2)oarg U N(a 5)(a 11))))).
Local Lemma recover G z W R V H LV LH B P T M n D E c s h A g
 (model0:derives G(model B P(Succ B)))(six0:derives G(TypingProgram.model B P(Succ B)T))(labels:derives G(CertificateLabels.model B M))
 (input:derives G(Endpoint.input W R V H LV LH n D E c s h A g))(fit:Install.fit G(Children.key_bound z)[n;D;E;c;s;A;g])
 (room:le G(Children.width z)B):derives G(CertificateLabels.paired B M B T n D E c s h A g).
Proof.
 pose(a:=and_right _ _ _ input);pose(b:=and_right _ _ _ a).
 apply(Endpoint.at_receiver G(Children.key_bound z) W R V H LV LH B P B T B M n D E c s h A g
    (and_left _ _ _ input)(and_left _ _ _ a)(and_left _ _ _ b)model0 six0 labels(and_right _ _ _ b)fit room room).
 eapply transitive;[|exact room];unfold Children.key_bound,Children.width;rewrite <-ArithmeticTermTowerBounds.iterate_add.
 apply ArithmeticTermTowerBounds.height_monotone;lia.
Qed.
Theorem at_models G e a h v F L U N x y cf cu c B P T M PH W1 R1 V1 H1 L1 K1 W2 R2 V2 H2 L2 K2 ofn oarg
 (base:derives G(HitTyping.models e))(fund:derives G(RoundBudget.funding e))
 (site:HitTyping.site G e a h v F L U N x y cf cu c)
 (fn:derives G(Endpoint.input W1 R1 V1 H1 L1 K1(a 0)(a 1)(a 2)ofn F L(HitTyping.product a)(a 13)))
 (arg:derives G(Endpoint.input W2 R2 V2 H2 L2 K2(a 0)(a 1)(a 2)oarg U N(a 5)(a 11)))
 (fkey:le G ofn(Children.key_bound(e 20)))(ukey:le G oarg(Children.key_bound(e 20)))
 (room:le G(Children.width(e 20))B)(raw:derives G(model B P(Succ B)))
 (six:derives G(TypingProgram.model B P(Succ B)T))(labels:derives G(CertificateLabels.model B M))
 (pass:derives G(DegreeProgram.table B B P PH)):derives G(evidence B P T M PH a(Succ(e 4))F L U N x y ofn oarg).
Proof.
 destruct site as [whole op val orig run opr argv fire].
 pose(fnfit:=Children.fields _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fund op opr fkey).
 pose(argfit:=Children.fields _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fund val argv ukey).
 assert(inc:le G(e 2)B).
 { eapply left_equality;[apply ArithmeticEquality.ArithmeticEquality.symmetry;exact(and_left _ _ _ fund)|].
   eapply transitive;[|exact room];apply ArithmeticTermTowerBounds.height_monotone;lia. }
 pose(r:=Settings.raw G e base).
 pose(number:=fun tag xs (d:derives G(fact(e 11)(Succ(e 10))tag xs))=>
   ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ inc r raw(Settings.original _ _ base tag xs d)).
 apply and_intro.
 - eapply(Bank.copy_fact _ DegreeProgram.program);[exact inc|exact(ArithmeticSuccessorDeductions.successor_monotone _ _ _ inc)|
    exact(ArithmeticModelCarrier.original_included _ _ _ _ _ inc r raw)|exact(Settings.dest_pass _ _ base)|exact pass|
    exact(Settings.copied _ _ base _ _ fire)].
 - exact(and_intro _ _ _ (number _ _ (orig 0 _ _ eq_refl))(and_intro _ _ _ (number _ _ (orig 1 _ _ eq_refl))
     (and_intro _ _ _ (recover _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ raw six labels fn fnfit room)
      (recover _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ raw six labels arg argfit room)))).
Qed.
Print Assumptions at_models.
