(** Source proof, physical cut, and receiving models may all be independent.
    The private comparison width never enters the price of the output key. *)
From ManuscriptPricedSubject Require AtCut Result Prefix Body.
From ManuscriptHitSubject Require Join.
From ManuscriptCompactGuards Require Guards.
From ManuscriptSourceSix Require Import SignedRows.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews.
From ManuscriptErasureSubstitute Require Import RawWrites AnswerViews.
From ManuscriptUntaggedEquality Require StageAllocation StageModels.
From ManuscriptPassLabels Require Quotation.
From ManuscriptArithmeticPass Require DegreeProgram.
From ManuscriptPassPreservation Require Firing.
From ManuscriptPassCertificateCost Require Double.
From AgreementIntegration Require AgreementRebase.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticTermTowerBounds ArithmeticModelCarrier.
Import ListNotations StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation Q:=Double.ceiling. Local Abbreviation le G a b:=(derives G(Le a b)).
Local Abbreviation ap:=(binary TApp). Local Abbreviation lam:=(binary TLam).
Local Abbreviation md W R:=(model W R(Succ W)). Local Abbreviation six V H W R:=(TypingProgram.model V R(Succ W)H).
Definition seed W V Wg d h:=Quotation.sum[W;V;Wg;d;h].
Section At.
Variables (G:list formula)(W R V H Wg Pg U P X K B n f u F a b v x l r g ev ef eu d h:term).
Context (old:derives G(md W R))(ty:derives G(six V H W R))(physical:derives G(md Wg Pg))
 (dst:derives G(md U P))(recv:derives G(six X K U P))(head:derives G(Eq F(lam a b)))
 (op:derives G(erases V H n f l))(arg:derives G(erases V H n u r))
 (fn:derives G(erases V H n F g))(val':derives G(erases V H n v ev))
 (left:derives G(SignedRows.row V H n ef l g))(right:derives G(SignedRows.row V H n eu r ev))
 (r0:le G r(Q d))(g0:le G g(Q d))(v0:le G ev(Q d))(ef0:le G ef(Q h))(eu0:le G eu(Q h))
 (wu:le G(Guards.width B)U)(wx:le G(Guards.width B)X)(dn:le G n B)(ds:le G(ap f u)B)(dt:le G x B)(db:le G(Prefix.output d h)B).
Theorem from_cut (cut:derives G(sub Wg Pg Zero v b x)):
 derives G(Result.result X K n(ap f u)(ap l r)x(Prefix.output d h)).
Proof.
 pose(z:=seed W V Wg d h);pose(fit:=fun i=>Quotation.inside G[W;V;Wg;d;h]i).
 pose(lambda:=transport_input _ _ _ _ _ _ _ _ (eq_reflexivity _ _)head fn).
 eapply(StageAllocation.open_at G z 0 1(fun _=>0));intros J j m A L group.
 rewrite Result.result_ren,Body.output_ren,!ArithmeticBinaryConstructors.binary_rename.
 pose(raw:=StageModels.raw_model _ _ _ _ _ _ group).
 pose(ts:=snd(StageModels.members _ _ _ _ _ _ group 0 ltac:(lia))).
 assert(store:forall o xs,derives J(fact(rn j H)(Succ(rn j V))o xs)->derives J(fact(L 0)(Succ(rn j z))o xs)).
 { intros o xs row;eapply AgreementRebase.store;[AtCut.original m old|exact raw|exact(m _ (fit 0))|
 AtCut.joint m ty|exact ts|exact(m _ (fit 1))|exact row]. }
 apply(AtCut.run J(rn j z)(rn j z)A(rn j z)(L 0)(rn j U)(rn j P)(rn j X)(rn j K)(rn j B)
  (rn j n)(rn j f)(rn j u)(rn j a)(rn j b)(rn j v)(rn j x)(rn j l)(rn j r)(rn j g)(rn j ev)(rn j ef)(rn j eu)(rn j d)(rn j h)
  raw ts).
 - AtCut.original m dst.
 - AtCut.joint m recv.
 - apply reflexive.
 - apply reflexive.
 - exact(m _ (fit 3)).
 - exact(m _ (fit 4)).
 - apply store;Join.carried m op.
 - apply store;Join.carried m arg.
 - apply store;Join.carried m lambda.
 - apply store;Join.carried m val'.
 - apply store;Join.carried m left.
 - apply store;Join.carried m right.
 - eapply ArithmeticModelCarrier.original_fact;[exact(m _ (fit 2))|AtCut.original m physical|exact raw|Join.carried m cut].
 - exact(m _ r0).
 - exact(m _ g0).
 - exact(m _ v0).
 - exact(m _ ef0).
 - exact(m _ eu0).
 - AtCut.capacity m wu.
 - AtCut.capacity m wx.
 - exact(m _ dn).
 - AtCut.appl m ds.
 - exact(m _ dt).
 - exact(m _ db).
Qed.
Theorem from_link S T degree tag marks vl y (pass:derives G(DegreeProgram.table S Wg Pg T))
 (hit:derives G(DegreeProgram.link S T degree(lam a b)(lam tag marks)v vl x y(Succ Zero))):
 derives G(Result.result X K n(ap f u)(ap l r)x(Prefix.output d h)).
Proof. apply from_cut;exact(and_left _ _ _(Firing.fired _ _ _ _ _ _ _ _ _ _ _ _ _ _ pass hit)). Qed.
End At.
Print Assumptions from_cut.
Print Assumptions from_link.
