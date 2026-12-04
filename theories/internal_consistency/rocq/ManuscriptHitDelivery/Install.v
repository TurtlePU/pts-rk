(** Install the generated body and operand in one bank and use the exact
    family's comparison from generation at the old operator judgment. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticEquality ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptFiringDomain Require Operand.
From ManuscriptReachSetup Require Models.
From ManuscriptReachComputation Require Computation.
From ManuscriptHitGeneration Require Tables Family Report.
From ManuscriptConvertedHit Require Case.
From ManuscriptHitCommon Require Receiver Orientation.
From ManuscriptHitCaller Require FamilyPath.
From ManuscriptHitReturn Require Return.
From ManuscriptHitDelivery Require Stage.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation cut:=Computation.cut.
Local Abbreviation paired:=CertificateLabels.paired.
Local Opaque ArithmeticTermTowerBounds.iterate.
Lemma regrade G L K V H n D E c s h T i j (eq:derives G(Eq j i))
 (row:derives G(paired L K V H n D E c s h T i)):derives G(paired L K V H n D E c s h T j).
Proof.
 apply and_intro;[|exact(and_right _ _ _ row)].
 eapply(ArithmeticFactTransport.transport _ _ _ _ [n;D;E;c;s;T;i]);[|exact(and_left _ _ _ row)].
 repeat split;first[apply eq_reflexivity|apply symmetry,eq|exact tt].
Qed.
Theorem inside G e a p r R H K U P X M(site:Case.site G e a)(bank:Tables.bank G e p)
 (common:Receiver.worlds G(Stage.stage e)R H K)(dst:Receiver.worlds G U P X M)
 (room:derives G(Le(Stage.width e)U))
 (body:derives G(Computation.old_body(Tables.width e)(p 2)(Tables.width e)(p 3)(Stage.layout e a r)))
 (operand:derives G(Computation.old_operand(Tables.width e)(p 2)(Tables.width e)(p 3)(Stage.layout e a r)))
 (subject:derives G(cut(Tables.raw_width e)(p 0)(a 5)(r 1)(a 7)))
 (marks:derives G(cut(Tables.raw_width e)(p 0)(a 6)(r 2)(a 8)))
 (comparison:derives G(Family.comparison(Tables.width e)(p 2)(e 6)(r 3)(a 12))):
 derives G(Operand.held U X M(e 6)(e 7)(e 8)(a 7)(a 8)(a 15)(a 14)).
Proof.
 pose(gen:=Stage.models _ _ _ bank);pose(gfit:=Stage.generation G e).
 pose(orig:=Case.source site);pose(ofit:=Stage.before G e).
 pose(oldfit:=Receiver.larger _ _ _ _ _ _ ofit(Stage.including _ _)).
 pose(family:=FamilyPath.from_comparison G (Tables.width e)(e 0)(e 1)(e 2)(e 3)
  (Tables.raw_width e)(p 0)(Tables.width e)(p 2)(Stage.stage e)R(Stage.stage e)H
  (e 6)(e 7)(e 8)(a 1)(a 3)(a 9)(a 10)(a 11)(a 12)(r 3)(e 9)
  (Models.raw orig)(Models.six orig)(Models.raw gen)(Models.six gen)(Models.raw common)(Models.six common)
  (Receiver.typing_width ofit)(Receiver.raw_width ofit)(Receiver.raw_width gfit)(Receiver.typing_width gfit)
  (reflexive _ _)(reflexive _ _)(and_left _ _ _ (Case.operator site))comparison).
 pose(args:=Orientation.reverse _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ orig common ofit(Stage.reverse_fee _ _)(Case.argument_path site)).
 apply(Return.from_paths G(Stage.stage e)R(Stage.stage e)H(Stage.stage e)K(Stage.layout e a r)
   (a 7)(a 8)(a 16)(a 12)(a 15)U P X M common);[ | | | | |exact family|exact args|exact dst|exact room].
 - exact(Models.copy _ _ _ _ _ _ _ _ _ _ _ _ _ (Computation.body_fields(Stage.layout e a r))
   gen common(Receiver.raw_width gfit)(Receiver.typing_width gfit)(Receiver.label_width gfit)body).
 - exact(Models.copy _ _ _ _ _ _ _ _ _ _ _ _ _ (Computation.operand_fields(Stage.layout e a r))
   gen common(Receiver.raw_width gfit)(Receiver.typing_width gfit)(Receiver.label_width gfit)operand).
 - eapply Receiver.raw_row;[exact gen|exact common|exact gfit|exact subject].
 - eapply Receiver.raw_row;[exact gen|exact common|exact gfit|exact marks].
 - eapply Receiver.raw_row;[exact orig|exact common|exact oldfit|exact(Case.old_cut site)].
Qed.
