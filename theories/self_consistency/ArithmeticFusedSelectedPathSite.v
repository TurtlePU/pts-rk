(** Price the actual application at any depth in the selected copy.
    The replacement row used by the physical grade comparison is obtained
    by offsetting the preceding operand, including under nested binders. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDigitBounds ArithmeticFactTransport ArithmeticRankStampNodes ArithmeticRankedOffsetSupply ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticRankStampShiftSupply
 ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetGradeRecovery ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticSelectedStampWitness
 ArithmeticSelectedStampLeaves ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses
 ArithmeticUniformSweepSite ArithmeticRankedOccurrenceInduction ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyOffers
 ArithmeticFusedSelectedQuery ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQuerySite ArithmeticFusedSelectedQueryCall ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedApplication
 ArithmeticFusedSelectedContext ArithmeticFusedSelectedPathQuery ArithmeticFusedSelectedPathKeys ArithmeticFusedSelectedPathStart ArithmeticFusedSelectedPathTable ArithmeticOriginalApplicationOccurrences.
Module ArithmeticFusedSelectedPathSite.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedSelectedPathQuery.ArithmeticFusedSelectedPathQuery.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation state:=ArithmeticFusedSelectedContext.state.
Local Abbreviation funded:=ArithmeticFusedSelectedPathStart.funded. Local Abbreviation operand:=ArithmeticFusedSelectedQueryCall.operand.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation base:=ArithmeticOffsetSubstitutionSetup.raw_source_bound. Local Abbreviation src:=ArithmeticOffsetSubstitutionSetup.raw_source_table.
Local Abbreviation size:=ArithmeticRankStampShiftSupply.size. Local Abbreviation model:=ArithmeticRankedRedexCases.model_at. Local Abbreviation entry:=ArithmeticRankedRedexCases.entry.
Local Abbreviation table:=ArithmeticOffsetGradeRecovery.table. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation app:=(binary TApp). Local Abbreviation stamp:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation site:=ArithmeticUniformSweepSite.site.
Local Abbreviation app_rule:=ArithmeticRankedRedexProgram.Application. Local Abbreviation Q:=ArithmeticFusedSelectedQuery.motive.
Local Abbreviation pair:=ArithmeticFusedOccurrenceCopyRequests.key. Local Abbreviation book:=ArithmeticFusedSelectedPathTable.book. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap.
Local Abbreviation source:=ArithmeticFusedSelectedSpineSyntax.data.
Definition offset_table v P Z:=table(size(v 0)(base P))Z(src P)(Succ(base P)).
Definition ranked G X P w v N E k n x t T d h Z (fund:derives G(funded X P w))(O:derives G(operand v d(w 3)w h))
 (C:derives G(state X P w N E k n x))(typed:derives G(ty(obs X)N E t T))(M:derives G(model(offset_table v P Z))):
 derives G(entry(offset_table v P Z)d n x(w 6)(w 7)h).
Proof.
 assert(amount:derives G(Le k(ArithmeticOffsetSubstitutionSetup.source_bound P))).
 { eapply transitive;[|exact(and_left _ _ _ (and_right _ _ _ fund))].
   eapply transitive;[|exact(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 typed)].
   eapply ArithmeticOrderDeductions.right_equality;[apply symmetry;exact(and_left _ _ _ C)|apply ArithmeticDigitBounds.extend_left]. }
 pose(res:=ArithmeticRankedOffsetSupply.term G P(v 0)(v 1)(v 2)(v 3)Z d(w 3)(w 5)(w 6)(w 7)h Zero k x
   (and_left _ _ _ fund)(and_left _ _ _ O)(and_right _ _ _ O)M amount(zero _ _)(and_right _ _ _ (and_right _ _ _ fund))
   (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ C)))).
 eapply ArithmeticFactTransport.transport;[|eapply and_right;exact res];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;exact(and_left _ _ _ (and_right _ _ _ C))].
Qed.
Definition local(w:fs)N E k x j:=match j with 0=>N|1=>E|4=>k|5=>x|_=>w j end.
Definition site_fields (a s:fs):=a 31=s 1 /\ a 17=s 2 /\ a 18=s 3 /\ a 19=s 4 /\ a 20=s 5 /\ a 21=s 10.
Definition prices G X P w v a p q s old d u d0 h Z A
 (M:derives G(ready X))(F:derives G(funded X P w))(C:derives G(cm(box w)))(O:derives G(operand v d0(w 3)w h))
 (Z0:derives G(model(offset_table v P Z)))(H:derives G(whole X P w a))(E:site_fields a s)(S:site G A p q d(app_rule old)s u):
 derives G(And(Eq(source a 3)(s 7))(Eq(source a 5)(s 10))).
Proof.
 destruct E as [en [ef [ex [elf [elx eg]]]]].
 pose(orig:=and_left _ _ _ (and_right _ _ _ H));pose(pos:=and_right _ _ _ (and_right _ _ _ H)).
 pose(typed:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ orig))).
 pose(at_rank:=ranked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F O(and_left _ _ _ pos)typed Z0).
 pose(params:=local w(a 28)(a 29)(a 30)(a 32)).
 eapply(ArithmeticFusedSelectedQuerySite.prices G X params p q(offset_table v P Z)s(source a)(a 0)(a 1)(a 2)d u d0(a 31)h old A).
 - exact M.
 - exact orig.
 - eapply and_left;eapply and_right;exact pos.
 - exact C.
 - exact Z0.
 - exact at_rank.
 - rewrite <-ef,<-ex,<-elf,<-elx,<-eg;do 2 eapply and_right;exact pos.
 - exact S.
Qed.
Theorem offer G X P w v a p q s old d u d0 h Z A
 (M:derives G(ready X))(F:derives G(funded X P w))(C:derives G(cm(box w)))(O:derives G(operand v d0(w 3)w h))
 (Z0:derives G(model(offset_table v P Z)))(H:derives G(whole X P w a))(E:site_fields a s)(S:site G A p q d(app_rule old)s u)
 (B:derives G(book X P w(p 29)))(V:p 30=cap X w)(zeroes:forall i,22<=i<28->a i=Zero):
 derives G(ArithmeticFusedOccurrenceCopyOffers.offers Q p(s 1)(app(s 2)(s 3))(stamp(s 10)(s 4)(s 5))).
Proof.
 pose(pr:=prices _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M F C O Z0 H E S).
 pose proof(ArithmeticFusedSelectedPathKeys.at_position G X P w p Function a B V H zeroes)as key.
 destruct E as [depth [fn [x [lab [lbl grade]]]]].
 eapply(ArithmeticFusedOccurrenceCopyOffers.at_input G Q A p q d old s u S).
 change(derives G(ArithmeticFusedSelectedQuery.cell p Zero(a 31)(a 17)(a 19)(source a 3)(source a 5)))in key.
 rewrite depth,fn,lab in key;eapply ArithmeticFactTransport.transport;[|exact key];repeat first[split|exact tt|apply eq_reflexivity|exact(and_left _ _ _ pr)|exact(and_right _ _ _ pr)].
Qed.
End ArithmeticFusedSelectedPathSite.
Print Assumptions ArithmeticFusedSelectedPathSite.offer.
