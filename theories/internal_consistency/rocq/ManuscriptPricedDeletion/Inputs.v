(** Source widths and the independent cut oracle pay only for scratch.
    The charged payload and the compact trace table come from the caller. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTermTowerBounds ArithmeticModelCarrier.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptRoundPropagation Require Room.
From ManuscriptDeletionWalk Require Services.
From ManuscriptPassTelescope Require LookupBanks.
From ManuscriptCompactHit Require Prepared.
From ManuscriptReachSetup Require Models Endpoint Standalone.
From ManuscriptReachComputation Require Computation.
From ManuscriptReachRoot Require Layout.
From ManuscriptPricedDeletion Require Pick SmallTable Leaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Opaque ArithmeticTermTowerBounds.iterate.
Definition seed W V L CW F:=Add(Add(Standalone.base W V L)CW)F.
Lemma fits G W V L CW F:let z:=seed W V L CW F in
 (le G W z * le G V z * le G L z * le G CW z * le G F z)%type.
Proof.
 pose(add:=ArithmeticAdditionCancellation.extend_right G);pose(last:=ArithmeticDigitBounds.extend_left G).
 pose(base:=Standalone.base W V L);pose(r:=add(Add base CW)F);pose(lo:=transitive _ _ _ _ (add base CW)r).
 pose(left:=transitive _ _ _ _ (add(Add W V)L)lo).
 exact(transitive _ _ _ _ (add W V)left,transitive _ _ _ _ (last W V)left,
       transitive _ _ _ _ (last(Add W V)L)lo,transitive _ _ _ _ (last base CW)r,last(Add base CW)F).
Qed.
Theorem select G p next W R V H L K CW CR k a tail B F X S d h
 (old:Models.models G W R V H L K)(body:derives G(Computation.old_body V H L K a))
 (arg:derives G(Computation.old_operand V H L K a))(raw:derives G(model CW CR(Succ CW)))
 (cuts:derives G(Computation.old_cuts CW CR a))(shape:derives G(Eq(a 5)(unary(Leaves.tag k)tail)))
 (s:le G(a 13)B)(l:le G(a 14)B)(t:le G(a 15)B)(budget:SmallTable.budget G F X S B(a 10)(a 5)d h)
 (built:Endpoint.prices G p(seed W V L CW F))(layout:Standalone.destination p)
 (bank:Prepared.bank G p next)(incoming:Models.source G p)(dst:Models.receiver G p):
 (derives G(SmallTable.output p a B F X S)*derives G(Layout.cut p(a 11)(a 8)(a 15)))%type.
Proof.
 destruct(fits G W V L CW F)as [[[[w v]ell]cw]f].
 rewrite <-(Endpoint.six_width _ _ _ built)in w,v,ell,cw,f.
 pose(mid:=Endpoint.six_fits _ _ _ built).
 pose(wide:=ArithmeticTermTowerBounds.increasing 112 G(p 0)).
 assert(wr:le G W(p 3))by(rewrite(Endpoint.raw_width _ _ _ built);exact(transitive _ _ _ _ w wide)).
 assert(cwr:le G CW(p 3))by(rewrite(Endpoint.raw_width _ _ _ built);exact(transitive _ _ _ _ cw wide)).
 assert(lab:le G L(p 18))by(rewrite(Endpoint.label_width _ _ _ built),<-(Endpoint.six_width _ _ _ built);exact ell).
 pose(b:=Models.copy _ _ _ _ _ _ _ _ _ _ _ _ _ (Computation.body_fields a)old incoming wr v lab body).
 pose(u:=Models.copy _ _ _ _ _ _ _ _ _ _ _ _ _ (Computation.operand_fields a)old incoming wr v lab arg).
 assert(lr:le G L(p 16))by(rewrite(Standalone.label_width _ layout);eapply transitive;
  [exact(transitive _ _ _ _ ell mid)|apply(ArithmeticTermTowerBounds.increasing 1792)]).
 pose(raws:=Services.raw_banks _ p(Prepared.fixed _ _ _ bank)).
 pose(step:=transitive _ _ _ _ (LookupBanks.sz _ _ raws)(LookupBanks.zw _ _ raws)).
 pose(u':=Models.copy _ _ _ _ _ _ _ _ _ _ _ _ _ (Computation.operand_fields a)old dst
   (transitive _ _ _ _ wr step)(transitive _ _ _ _ v(Services.receiver _ p 10 _ eq_refl (Prepared.fixed _ _ _ bank)))lr arg).
 pose(copy:=fun xs=>ArithmeticModelCarrier.original_fact G CW(p 3)CR(p 2)Substitute xs cwr raw(Models.raw incoming)).
 pose(left:=and_left _ _ _ cuts);pose(rest:=and_right _ _ _ cuts);pose(right:=and_left _ _ _ rest);pose(typecut:=and_right _ _ _ rest).
 pose(nfit:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0(and_left _ _ _ arg))(transitive _ _ _ _ v mid)).
 pose(out:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 3 left)(transitive _ _ _ _ cw mid)).
 assert(window:le G(p 20)(p 21))by(rewrite(Standalone.credit_width _ layout);apply reflexive).
 assert(fit:le G F(p 21))by(rewrite(Standalone.credit_width _ layout),(Standalone.payload _ layout);
  exact(transitive _ _ _ _ (transitive _ _ _ _ f mid)(ArithmeticTermTowerBounds.increasing 1088 G(p 30)))).
 split.
 - apply(Pick.from_rows G p next a k tail B(p 30)F X S d h bank window b(and_left _ _ _ u)u'
   (copy _ left)(copy _ right)(copy _ typecut)shape nfit out);[|exact s|exact l|exact t|exact fit|exact budget].
   rewrite(Standalone.raw_width _ layout);apply ArithmeticTermTowerBounds.height_monotone;lia.
 - exact(ArithmeticModelCarrier.original_fact G CW(p 12)CR(p 13)Substitute _ (transitive _ _ _ _ cwr step)raw(Models.raw dst)typecut).
Qed.
