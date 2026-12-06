(** Price both contextual lifts on the original forward child proofs, and
    pay row storage from the fixed subject window. *)
From ManuscriptHitSubject Require Window.
From ManuscriptPricedLift Require Application Endpoint Profile.
From ManuscriptSourceSix Require Import Receiver.
From AgreementIntegration Require AgreementRebase.
From ManuscriptArithmeticTyping Require TypingRows.
From PTSrk.SelfConsistency Require Import ArithmeticContextInsertionSyntax ArithmeticAdditionOrder.
From AgreementIntegration Require Import AgreementApplicationBudget AgreementApplicationResult.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptUntaggedEquality Require StagePrices.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptArithmeticDecoration Require Storage.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticTypedSourceApplicationRules.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation Q:=Double.ceiling. Local Abbreviation steps:=Storage.steps.
Local Abbreviation le G s t:=(derives G(Le s t)).
Local Abbreviation ap:=(binary TApp).
Definition height d h:=steps 14(Application.exponent d h).
Definition output d h:=Q(steps 15(height d h)).
Lemma fee G z n f g u v d h (fit:Workspace.small G(SignedRows.regs[n;f;g;u;v;d;h])z):
 le G (Application.fee n(Application.exponent d h)(ap f u)(ap g u)(ap g v))(it 2048 z).
Proof.
 pose(a:=SignedRows.regs[n;f;g;u;v;d;h]).
 pose(q:=codes[Var 0;Profile.limit(Var 5)(Var 6);Profile.limit(Var 5)(Var 6);
   ap(Var 1)(Var 3);ap(Var 2)(Var 3);ap(Var 2)(Var 4)]).
 assert(bill:le G(subst_term a q)(Workspace.price z))by(apply Workspace.pay;[vm_compute;lia|exact fit]).
 unfold q in bill;rewrite TypingRows.codes_sub in bill;cbn [map]in bill;
 rewrite !Profile.limit_sub,!ArithmeticContextInsertionSyntax.binary_subst in bill.
 eapply transitive;[exact(ArithmeticTermTowerBounds.monotone 256 G _ _ bill)|].
 exact(ArithmeticTermTowerBounds.height_monotone 512 2048 ltac:(lia) G z).
Qed.
Theorem selected G z V H W R P K (world:Window.frame G z V H W R P K) n f g u v e j d h
 (D:le G d z)(H0:le G h z)(scu:derives G(scope P(Window.raw_width z)n u))(scg:derives G(scope P(Window.raw_width z)n g))
 (op:derives G(SignedRows.row V H n e f g))(arg:derives G(SignedRows.row V H n j u v))
 (u0:le G u(Q d))(g0:le G g(Q d))(e0:le G e(Q h))(j0:le G j(Q h)):
 derives G(Endpoint.answer(it 2048 z)(K 1)n(Q(height d h))(ap f u)(ap g v)).
Proof.
 pose(src:=Window.member _ _ _ _ _ _ _ _ world 0 ltac:(lia));pose(dst:=Window.member _ _ _ _ _ _ _ _ world 1 ltac:(lia)).
 pose(raw:=Window.raw_model _ _ _ _ _ _ _ _ world).
 pose(small:=fun op xs (edge:derives G(fact H(Succ V)op xs))i=>transitive _ _ _ _ (Workspace.field _ _ _ _ _ i edge)(Window.six_bound world)).
 pose(inc:=ArithmeticTermTowerBounds.increasing 512 G z).
 assert(copy:forall op xs,derives G(fact H(Succ V)op xs)->derives G(fact(K 0)(Succ(it 512 z))op xs)).
 { intros o xs row;eapply AgreementRebase.store;[exact(Window.source world)|exact raw| |exact(Window.joint world)|exact src| |exact row].
   - exact(transitive _ _ _ _ (Window.raw_bound world)(ArithmeticTermTowerBounds.increasing 2112 G z)).
   - exact(transitive _ _ _ _ (Window.six_bound world)inc). }
 assert(base_room:forall side,le G side z->le G(SignedApplication.base(it 512 z)side)(Window.raw_width z)).
 { intros side L;eapply transitive;[|exact(StagePrices.paid G false StagePrices.variable 512 2112 z ltac:(vm_compute;lia))].
   apply ArithmeticTermTowerBounds.monotone,ArithmeticAdditionOrder.monotone;[apply reflexive|exact(transitive _ _ _ _ L inc)]. }
 assert(map_room:forall side,le G side z->le G(receiver(SignedApplication.cap(it 512 z)side))(it 2048 z)).
 { intros side L;eapply transitive;[|exact(StagePrices.paid G true StagePrices.variable 512 2048 z ltac:(vm_compute;lia))].
   unfold receiver;do 4 apply ArithmeticTermTowerBounds.monotone;apply Receiver.cap_mono;exact(transitive _ _ _ _ L inc). }
 refine(Application.both G(it 512 z)(K 0)P(Window.raw_width z)(it 2048 z)(K 1)n f g u v e j d h src dst raw
  (ArithmeticTermTowerBounds.height_monotone 512 2048 ltac:(lia) G z)
  (base_room _ (small _ _ arg 2))(base_room _ (small _ _ op 3))(map_room _ (small _ _ arg 2))(map_room _ (small _ _ op 3)) _
  scu scg (copy _ _ op)(copy _ _ arg)u0 g0 e0 j0).
 apply fee;intros [|[|[|[|[|[|[|i]]]]]]];first[exact(small _ _ op 0)|exact(small _ _ op 2)|exact(small _ _ op 3)|
 exact(small _ _ arg 2)|exact(small _ _ arg 3)|exact D|exact H0|destruct i;apply zero].
Qed.
Print Assumptions selected.
