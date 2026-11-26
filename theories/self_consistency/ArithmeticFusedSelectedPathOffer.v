(** The canonical query is installed at a physical application in the
    selected copy. Neutral operators use the rooted source path. Lambda
    operators recover the two prices of the selected variable's operand. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticHereditaryNormalSetup
 ArithmeticSelectedStampStorage ArithmeticSelectedStampViews ArithmeticSelectedProductRoot ArithmeticOccurrenceCopyDescent ArithmeticUniformRankedNodes ArithmeticRankedRedexCases
 ArithmeticRankedRedexProgram ArithmeticUniformSweepSite ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyRequests
 ArithmeticFusedOccurrenceCopyOffers ArithmeticFusedOccurrenceCopyCanonicalQuery ArithmeticFusedSelectedQueryCall ArithmeticFusedSelectedQuery ArithmeticFusedSelectedQuerySource
 ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedContext ArithmeticFusedSelectedPathQuery ArithmeticFusedSelectedPathTable ArithmeticFusedSelectedPathKeys
 ArithmeticFusedSelectedPathStart ArithmeticFusedSelectedPathSite ArithmeticFusedSelectedPathLambda.
Module ArithmeticFusedSelectedPathOffer.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedSelectedPathQuery.ArithmeticFusedSelectedPathQuery.
Local Abbreviation label:=ArithmeticFusedSelectedSpineSyntax.data. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation Q:=ArithmeticFusedSelectedQuery.motive.
Local Abbreviation canonical:=ArithmeticFusedOccurrenceCopyCanonicalQuery.motive. Local Abbreviation read:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation root:=ArithmeticSelectedProductRoot.root. Local Abbreviation pos:=ArithmeticFusedSelectedContext.position.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation operand:=ArithmeticFusedSelectedQueryCall.operand. Local Abbreviation funded:=ArithmeticFusedSelectedPathStart.funded.
Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation app_rule:=ArithmeticRankedRedexProgram.Application. Local Abbreviation model:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation booked:=ArithmeticFusedSelectedPathTable.book. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap.
Local Abbreviation app:=(binary TApp). Local Abbreviation stamp:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation table:=ArithmeticFusedSelectedPathSite.offset_table.
Definition operator G X P w a (M:derives G(ready X))(C:derives G(cm(box w)))(H:derives G(whole X P w a)):
 derives G(pos X P w(a 28)(a 29)(a 30)(a 31)(a 32)(a 0)(label a 10)(a 17)(a 19)).
Proof.
 pose(D:=and_right _ _ _ (and_right _ _ _ H));pose(Y:=obs X).
 pose(sm:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ M)))).
 pose(guards:=ArithmeticSelectedStampViews.application G(ArithmeticSelectedStampStorage.size Y)(selections X)(syntax_bound Y)(syntax_table Y)
  (a 28)(a 30)(a 0)(a 1)(label a 10)(label a 12)(label a 5)(w 7)sm(and_left _ _ _ (and_right _ _ _ D))).
 pose(child:=ArithmeticOccurrenceCopyDescent.application G(box w)(a 30)(a 32)(w 6)(a 0)(a 1)(label a 10)(label a 12)(label a 5)
   (a 17)(a 18)(a 19)(a 20)(a 21)C(and_right _ _ _ (and_right _ _ _ D))).
 apply and_intro;[eapply and_left;exact D|apply and_intro;[eapply and_left;exact guards|eapply and_left;eapply and_right;exact child]].
Qed.
Theorem at_site G X P w v a p q s old d u d0 h Z A U V c cv a0 i b j
 (M:derives G(ready X))(F:derives G(funded X P w))(C:derives G(cm(box w)))(O:derives G(operand v d0(w 3)w h))
 (Z0:derives G(model(table v P Z)))(H:derives G(whole X P w a))(E:ArithmeticFusedSelectedPathSite.site_fields a s)(S:site G A p q d(app_rule old)s u)
 (B:derives G(booked X P w(p 29)))(bound:p 30=cap X w)(zeroes:forall i,22<=i<28->a i=Zero)
 (decl:derives G(root(prefixes X)(w 0)(w 1)U V c cv a0 i b j))
 (prior:derives G(Imp(shape true(w 5))(read v(w 3)(w 5)(w 6)i j))):
 derives G(ArithmeticFusedOccurrenceCopyOffers.offers(canonical Q)p(s 1)(app(s 2)(s 3))(stamp(s 10)(s 4)(s 5))).
Proof.
 pose(key0:=ArithmeticFusedSelectedPathKeys.at_position G X P w p Function a B bound H zeroes).
 pose(price:=ArithmeticFusedSelectedPathSite.prices _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M F C O Z0 H E S).
 pose proof(operator _ _ _ _ _ M C H)as here0.
 pose(origin:=and_left _ _ _ (and_right _ _ _ H)).
 destruct E as [depth [fn [x [tag [other grd]]]]];rewrite depth,fn,tag in here0.
 assert(input:derives G(ArithmeticFusedSelectedQuery.cell p Zero(s 1)(s 2)(s 4)(s 7)(s 10))).
 { rewrite <-depth,<-fn,<-tag;eapply ArithmeticFactTransport.transport;[|exact key0];repeat first[split|exact tt|apply eq_reflexivity|exact(and_left _ _ _ price)|exact(and_right _ _ _ price)]. }
 eapply(ArithmeticFusedOccurrenceCopyOffers.at_input G(canonical Q)A p q d old s u S).
 eapply or_elim;[exact(classical G(shape true(s 2)))| |].
 - apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_lambda;eapply ArithmeticFusedSelectedPathLambda.grades;
  [|apply under;exact(and_left _ _ _ price)|apply under;exact(and_right _ _ _ price)].
   eapply(ArithmeticFusedSelectedPathLambda.at_shaped _ X P w v(pars p)(a 28)(a 29)(a 30)(s 1)(a 32)(a 0)(a 1)(a 2)(label a)(s 2)(s 4)U V c cv a0 i b j d0 h(s 0)(s 6)_ Z).
   + apply under;exact M.
   + apply under;exact C.
   + apply under;exact F.
   + apply under;exact O.
   + apply under;exact here0.
   + apply under;exact origin.
   + apply under;exact decl.
   + apply under;exact prior.
   + apply under;eapply and_left;eapply and_right;eapply and_left;exact(ArithmeticUniformSweepSite.supplied0 S).
   + apply under;exact(fst(ArithmeticUniformSweepSite.checked S)).
   + apply here.
   + apply under;exact Z0.
 - apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_neutral;[apply under;exact input|apply here].
Qed.
End ArithmeticFusedSelectedPathOffer.
Print Assumptions ArithmeticFusedSelectedPathOffer.at_site.
