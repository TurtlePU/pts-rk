From Stdlib Require Import Lists.List Lia.
From ManuscriptFormationGraph Require CutState CutCollect CutRequests CutBranches CutPlan CutWalk CutClause RuleGraph MeasuredGraft GraftBudget Children.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedReplay Require Dispatch Inputs.
From ManuscriptOriginalReplay Require Clauses.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptArithmeticDecoration Require TagPackets.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticDomainSyntax ArithmeticCallCongruence ArithmeticCallSyntax ArithmeticCallEnvelope ArithmeticPairEnvelope ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticInductionSyntax ArithmeticTypedSourceApplicationRules ArithmeticSourceStageSelection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
From ManuscriptShiftInduction Require Selected Slots Emit.
From ManuscriptFullCutWalk Require History Site Donor Replay.
From ManuscriptArithmeticDecoration Require SubjectTags.
Require ManuscriptFullCutWalk.Variable ManuscriptFullCutWalk.Endpoint.
From ManuscriptFullCutObserver Require Seal Tables Schema Handler.
From ManuscriptFundedApplication Require Payment.
From ManuscriptFundedStructural Require Stage.
From ManuscriptPhysicalCutWalk Require Walk Ports Survive.
From ManuscriptFullCutSelected Require AtKey.
From PTSrk.SelfConsistency Require Import ArithmeticIndexBump.
From ManuscriptFundedVariable Require Visit CutLookup.
From ManuscriptFundedDepth Require Depth.
Local Abbreviation K:=ManuscriptFullCutObserver.Seal.observer.
Local Abbreviation X:=ManuscriptFullCutObserver.Tables.X.
Local Abbreviation Data:=ManuscriptFullCutWalk.Site.site.
Local Abbreviation lift:=ManuscriptFullCutWalk.Site.move.
Local Abbreviation prior:=ManuscriptFullCutWalk.Donor.history_move.



From ManuscriptAnnotatedRetag Require Tight Plans Account.
From ManuscriptMeasuredCut Require Planning Transport.
From ManuscriptFundedFrame Require Across.
Local Abbreviation req:=Planning.request.

Lemma linked G K e E c j p y (eqv:Across.agrees e E)(proof:derives G(Selected.link K e c j p y)):
 derives G(Selected.link K E c j p y).
Proof. unfold Selected.link. erewrite <-RoundLogic.call_ext;[exact proof|exact eqv]. Qed.
Lemma saved G e E j p h(eqv:Across.agrees e E)(proof:derives G(CutState.stored e j p h)):
 derives G(CutState.stored E j p h).
Proof. unfold CutState.stored,Depth.tree,Depth.row;rewrite <-(eqv 7),<-(eqv 5),<-(eqv 6),<-(eqv 3),<-(eqv 4);exact proof. Qed.
Lemma donor_move G e v J f (m:mv G J f)(D:Plans.at_donor G e v):Plans.at_donor J(act f e)(act f v).
Proof.
 intros L g mg q h written old.
 pose(hh:=fun i=>g(f i)). pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m mg).
 assert(eqv:Across.agrees(act g(act f e))(act hh e))by(intro i;apply ArithmeticEquality.rename_term_comp).
 pose(wr:=saved _ _ _ _ _ _ eqv written).
 pose(lk:=linked _ _ _ _ _ _ _ _ eqv old).
 unfold act at 2 in wr;cbv beta in wr;rewrite ArithmeticEquality.rename_term_comp in wr.
 unfold act at 2 3 4 in lk;cbv beta in lk;rewrite !ArithmeticEquality.rename_term_comp in lk.
 pose(out:=D L hh both q h wr lk).
 apply(linked _ _ (act hh e) _ _ _ _ _ (fun i=>eq_sym(eqv i))).
 change(derives L(Selected.link(K true)(act hh e)(rn g(rn f(v 0)))(rn g(rn f(v 1)))q(rn g(rn f(v 3))))).
 rewrite !ArithmeticEquality.rename_term_comp;exact out.
Qed.
Lemma ports G e E v p j ctx (eqv:Across.agrees E(Planning.board e))(fee:le G(e 11)(e 0))
 (from:CutPlan.selected_port G Frame.rel E v p j ctx):CutPlan.selected_port G req e v p j ctx.
Proof.
 intros J f h m edge measured.
 destruct(from J f h m edge ltac:(rewrite (eqv 3),(eqv 4);exact measured))as [request donor].
 split;[apply(Transport.seek _ _ _ _ _ _ _ _ _ _ _ (Transport.aligned f e E eqv)request)|].
 intros L g q k mg row small.
 eapply(Transport.reheight _ _ _ _ _ (rn g(rn f(E 11))) _ _ _ _ _ (mg _ (m _ fee))).
 pose(same:=Transport.aligned g _ _ (Transport.aligned f e E eqv)).
 pose(out:=donor L g q k mg (Account.stored _ _ _ _ _ _ same row)
    ltac:(change(le L k(rn g(rn f(E 5))));rewrite (eqv 5);exact small)).
 pose(link:=Transport.seek _ _ _ _ _ _ _ _ _ _ _ same out). unfold act at 2 3 4 in link;cbv beta in link;rewrite (eqv 9),(eqv 10) in link;exact link.
Qed.

Lemma finish G e E v s ctx p k (eqv:Across.agrees E(Planning.board e))
 (known:Plans.at_donor G E v)(src:derives G(CutBranches.setup e))
 (state:derives G(CutState.ready req true e v s))(history:derives G(Tight.past Tight.obs e s))
 (row:derives G(CutState.stored e ctx p k))(strict:le G(Succ(CutCredit.weak k(e 11)))s)
 (seek:CutRequests.seek G req false e(e 9)(e 10)(e 11)(v 3)p ctx k):
 derives G(Selected.answer(Tight.obs true)e(v 0)(v 1)(v 3)s).
Proof.
 pose(bounds:=CutBranches.bounds _ _ _ _ _ _ state);pose(cap:=and_right _ _ _ bounds).
 pose(less:=ArithmeticCallBounds.forget_successor _ _ _ strict).
 pose(arg:=and_right _ _ _(and_right _ _ _ src)).
 pose(ans:=Tight.call G Tight.obs false e s _ _ _ _ _ _ _ _ history strict(and_left _ _ _ arg)
  (and_right _ _ _ arg)row(reflexive _ _)(transitive _ _ _ _ less cap)seek).
 eapply(Selected.read _ _ _ _ _ _ _ _ ans);intros J f q l m stored paid link;rewrite Selected.moved.
 pose(same:=Transport.aligned f e E eqv).
 apply(Selected.put _ _ _ _ _ _ _ q l stored(transitive _ _ _ _ paid(m _ less))
   (m _ (transitive _ _ _ _ cap(CutBranches.cap_width _ _ src)))).
 rewrite (Tight.link _ _ _ _ _ _ _ same);apply(known J f m q l (Account.stored _ _ _ _ _ _ same stored)).
 rewrite (eqv 9),(eqv 10). rewrite <-(Tight.link _ _ _ _ _ _ _ same). exact link.
Qed.

Theorem run {G e E v s S a ps}(D:Account.job G true e E v s S RuleGraph.variable a ps) ctx
 (view:CutPlan.selected_port G Frame.rel E v(CutPlan.at_slot ps 0)(CutPlan.at_slot(RuleGraph.kids RuleGraph.variable a)0)ctx)
 (seen:Plans.at_donor G E v):derives G(Selected.answer(Tight.obs true)e(v 0)(v 1)(v 3)s).
Proof.
 pose(adapt:=ports _ _ _ _ _ _ _ (Account.agree D)(Account.height_room D)view).
 destruct(Account.children D 0 ltac:(cbn;lia))as [src below].
 eapply(Children.open_below _ _ _ _ _ _ below);intros J f h m edge depth;rewrite Selected.moved.
 destruct(adapt J f h m edge depth)as [request donor].
 pose(d:=Account.move D J f m).
 pose(strict:=CutBranches.smaller _ _ true _ _ _ _ (Account.state d)edge).
 pose(bounds:=CutBranches.bounds _ _ _ _ _ _ (Account.state d)).
 pose proof(m _ src)as tr;rewrite fact_rename in tr.
 pose(context:=Tight.call J Tight.obs true _ _ _ _ _ _ _ _ _ _ (Account.past d) strict tr depth
  (CutBranches.seed _ _ _ _ _ _ (Account.state d))(reflexive _ _)
  (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ strict)(and_right _ _ _ bounds))request).
 eapply(Selected.read _ _ _ _ _ _ _ _ context);intros L g p k mg row paid unused;rewrite Selected.moved.
 pose(d2:=Account.move d L g mg);pose(bound:=CutBranches.bounds _ _ _ _ _ _ (Account.state d2)).
 pose(price:=transitive _ _ _ _ (CutCredit.donor _ _ _ _ _ _ (mg _ edge)paid)(and_left _ _ _ bound)).
 pose(kroom:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right L k (rn g(rn f(e 11))))
  (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ price)
  (transitive _ _ _ _ (and_right _ _ _ bound)(CutBranches.cap_width _ _ (Account.setup d2))))).
 exact(finish L _ _ _ _ _ p k (Account.agree d2)(donor_move _ _ _ _ _ mg(donor_move _ _ _ _ _ m seen))
  (Account.setup d2)(Account.state d2)(Account.past d2)row price(donor L g p k mg row kroom)).
Qed.
Print Assumptions run.
