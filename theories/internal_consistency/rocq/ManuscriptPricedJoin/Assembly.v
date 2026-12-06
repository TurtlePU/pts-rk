(** Compare two selected erased cuts in four fixed six tables over one
    original model. The same right lambda serves both application lifts. *)
From ManuscriptPricedJoin Require Family Paths.
From ManuscriptPricedLift Require Packet.
From ManuscriptHitFamilies Require Bank Cuts Edges.
From ManuscriptUntaggedEquality Require Sites StageModels StagePrices.
From ManuscriptSourceSix Require Import ChurchCongruence.
From ManuscriptPassCertificateCost Require Double Physical.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews.
From ManuscriptErasureSubstitute Require Import RawWrites.
From AgreementIntegration Require AgreementRebase.
From PTSrk.SelfConsistency Require Import ArithmeticScopeViews ArithmeticBinaryConstructors
 ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G x y := (derives G(Le x y)).
Local Abbreviation Q := Double.ceiling.
Local Abbreviation six V H W R := (TypingProgram.model V R(Succ W)H).
Local Abbreviation raw W R := (model W R(Succ W)).
Local Opaque ArithmeticTermTowerBounds.iterate.

Lemma base G A side W (s:le G side A)(p:le G(Receiver.raw_width A)W) :
 le G(SignedApplication.base A side)W.
Proof. eapply transitive;[|exact p];apply ArithmeticTermTowerBounds.monotone,
 ArithmeticAdditionOrder.monotone;[apply reflexive|exact s]. Qed.
Lemma room G A side M (s:le G side A)(p:le G(Receiver.width A)M) :
 le G(ChurchCongruence.shell A side)M.
Proof. eapply transitive;[|exact p];unfold ChurchCongruence.shell,Receiver.width,AgreementApplicationBudget.receiver;
 do 4 apply ArithmeticTermTowerBounds.monotone;apply Receiver.cap_mono,s. Qed.

Theorem compare G z V H W R P K n u B T w b v D Y o t x y e f h
 (vw:le G V z)(ww:le G W z)(hz:le G(Family.price h)z)
 (old:derives G(raw W R))(joint:derives G(six V H W R))(bank:Bank.tables G z P K)
 (left:derives G(Cuts.side V H W R n u B T w b))(right:derives G(Cuts.side V H W R n v D Y o t))
 (body:derives G(SignedRows.row V H(Succ n)e b t))(arg:derives G(SignedRows.row V H n f w o))
 (lc:derives G(sub(Bank.raw_width z)P Zero w b x))(rc:derives G(sub(Bank.raw_width z)P Zero o t y))
 (bb:le G b(Q h))(bw:le G w(Q h))(bt:le G t(Q h))(bo:le G o(Q h))(be:le G e(Q h))(bf:le G f(Q h)):
 derives G(Sites.answer(Bank.width z)(K 3)(Family.price h)n x y).
Proof.
 pose(U:=Bank.raw_width z);pose(S:=it 512 z);pose(A:=it 2048 z);pose(M:=it 3584 z);pose(X:=Bank.width z).
 pose(orig:=StageModels.raw_model _ _ _ _ _ _ bank);pose(members:=StageModels.members _ _ _ _ _ _ bank).
 pose(src:=snd(members 0 ltac:(lia)));pose(abs:=snd(members 1 ltac:(lia)));
 pose(app:=snd(members 2 ltac:(lia)));pose(dst:=snd(members 3 ltac:(lia))).
 pose(rank:=fun i j (ok:i<=j)=>ArithmeticTermTowerBounds.height_monotone i j ok G z).
 pose(incl:=fun i=>ArithmeticTermTowerBounds.increasing i G z).
 pose(co:=and_left _ _ _ left);pose(cb:=and_left _ _ _(and_right _ _ _ left)).
 pose(ao:=and_left _ _ _ right);pose(at':=and_left _ _ _(and_right _ _ _ right)).
 pose(sc:=Edges.scoped G z V H W R U P vw ww old joint orig (rank 512 2560 ltac:(lia))).
 pose(fn:=Edges.abstraction G z V H W R U P vw ww old joint orig (rank 512 2560 ltac:(lia)) _ _ _ _ _ ao at').
 pose(parts:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.LamNode U P n TypingProgram.dummy t orig fn).
 pose(ann:=and_left _ _ _ parts).
 pose(wu:=transitive _ _ _ _ ww(incl 2560)).
 pose(cb0:=AgreementRebase.store _ _ _ _ _ _ _ _ _ _ _ old orig wu joint src
  (transitive _ _ _ _ vw(incl 512))body).
 pose(ca1:=AgreementRebase.store _ _ _ _ _ _ _ _ _ _ _ old orig wu joint abs
  (transitive _ _ _ _ vw(incl 2048))arg).
 pose(bodies:=Sites.put G S(K 0)(Q h)(Succ n)b t e be cb0).
 pose(operands:=Sites.put G A(K 1)(Q(Family.first h))n w o f
  (transitive _ _ _ _ bf(Double.mono _ _ _(Family.grow G(Family.side h)h)))ca1).
 pose(lifted:=Paths.lift G Packet.body S(K 0)P U A(K 1) TypingProgram.dummy n b t (Family.side h) h
  src abs orig (rank 512 2048 ltac:(lia))
  (StagePrices.paid G false StagePrices.binder 512 2560 z ltac:(vm_compute;lia))
  (StagePrices.paid G true StagePrices.binder 512 2048 z ltac:(vm_compute;lia))
  ann (Family.annotation G h)bodies).
 pose(full:=Family.abstraction G h t bt).
 assert(sa:le G(Q(Family.side h))A).
 { eapply transitive;[|exact(transitive _ _ _ _ hz(incl 2048))]. apply Double.mono.
   eapply transitive;[|apply Physical.steps_grow with(n:=21)].
   eapply transitive;[|apply Physical.steps_grow with(n:=24)]. apply ArithmeticAdditionCancellation.extend_right. }
 pose(rawspace:=StagePrices.paid G false StagePrices.variable 2048 2560 z ltac:(vm_compute;lia)).
 pose(sixspace:=StagePrices.paid G true StagePrices.variable 2048 3584 z ltac:(vm_compute;lia)).
 pose(grow:=rank 2048 3584 ltac:(lia)).
 pose(wp:=transitive _ _ _ _ bw(Double.bump 9 G h)).
 pose(side1:=transitive _ _ _ _ wp sa);pose(side2:=transitive _ _ _ _ full sa).
 pose(l:=Paths.lift G Packet.left A(K 1)P U M(K 2)w n (TypingProgram.lam TypingProgram.dummy b)
  (TypingProgram.lam TypingProgram.dummy t)(Family.side h)(Family.first h) abs app orig grow
  (base _ _ _ _ side1 rawspace)(room _ _ _ _ side1 sixspace)(sc _ _ _ co) wp lifted).
 pose(r:=Paths.lift G Packet.right A(K 1)P U M(K 2)(TypingProgram.lam TypingProgram.dummy t)
  n w o (Family.side h)(Family.first h) abs app orig grow
  (base _ _ _ _ side2 rawspace)(room _ _ _ _ side2 sixspace) fn full operands).
 pose(copy:=ChurchCongruence.copy G M(K 2)P(Succ U)X(K 3)n(Q(Family.second h))).
 pose(recv:=fun s t0 edge=>copy s t0 app dst (rank 3584 4226 ltac:(lia)) edge).
 pose(ticket:=transitive _ _ _ _ hz (transitive _ _ _ _ (incl 2560)(ArithmeticAdditionCancellation.extend_right G U M))).
 pose(larger:=fun a (p:le G a(Q h))=>transitive _ _ _ _ p(Family.original G h)).
 exact(Paths.finish G X(K 3)U P n b w x t o y (Add U M)(Family.second h)
  dst (Bank.beta_fee G z)(ArithmeticAdditionCancellation.extend_right G U M) ticket
  ann (sc _ _ _ cb)(sc _ _ _ co)(and_right _ _ _ parts)(sc _ _ _ ao) lc rc
  (larger _ bb)(larger _ bw)(larger _ bt)(larger _ bo)(recv _ _ l)(recv _ _ r)).
Qed.
Print Assumptions compare.
