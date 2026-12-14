(** Unconditional material alternative at a signed copied application:
    an inert current head, or an actual address where the captured
    variable and its replacement are applied, with the original
    typing and the checked marked substitution at that address. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticBinaryConstructors ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable
 ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedApplication ArithmeticRankedRedexProgram ArithmeticRankedOccurrenceInduction ArithmeticOccurrenceCopyDescent
 ArithmeticFusedOccurrenceCopySpineFrame ArithmeticFusedOccurrenceCopySpineFoldSyntax ArithmeticFusedOccurrenceCopySpineLocate ArithmeticFusedOccurrenceCopySpineLocation
 ArithmeticFusedOccurrenceCopySpineCapture ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedOccurrenceCopyAddress ArithmeticFusedOccurrenceCopyPositionTrack ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopySpineArrival.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi). Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation label:=ArithmeticFusedSelectedApplication.label.
Local Abbreviation roots:=ArithmeticFusedOccurrenceCopySpineLocate.roots. Local Abbreviation box:=ArithmeticFusedOccurrenceCopySpineFoldSyntax.box.
Local Abbreviation pos:=ArithmeticFusedOccurrenceCopySpineLocation.at_node. Local Abbreviation data:=ArithmeticFusedOccurrenceCopySpineLocate.resources. Local Abbreviation motive:=ArithmeticFusedOccurrenceCopySpineCapture.motive.
Local Abbreviation width:=ArithmeticFusedOccurrenceCopySpineCapture.width. Local Abbreviation found:=ArithmeticFusedOccurrenceCopySpineCapture.found. Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert.
Local Abbreviation sz:=ArithmeticFusedSelectedTypedMark.size. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation chart:=ArithmeticFusedSelectedTypedMarkTable.model. Local Abbreviation signed:=ArithmeticFusedSelectedTypedMark.row.
Local Abbreviation step:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models.
Definition source(e:fs)X:=((e 17=sz X)*(e 18=syntax_bound(obs X))*(e 19=syntax_table(obs X)))%type.
Definition limits G e X b f x T o uf ux bl br
 (r:data G e)(X0:source e X)(site:derives G(pos e b(app f x)(label o)(app uf ux)(tag(o 5)bl br)))
 (hdr:derives G(signed X(e 0)(e 1)(e 2)(app f x)T(label o)))(left:derives G(signed X(e 0)(e 1)(e 2)f(pi(o 0)(o 1))(o 10))):
 forall i,i<11->derives G(Le(nth i[b;f;x;T;label o;uf;ux;bl;br;o 5;pi(o 0)(o 1)]Zero)(width e)).
Proof.
 destruct X0 as [[hx hw]hg];pose(B:=e 10);pose(ground:=ArithmeticFusedOccurrenceCopySpineLocate.rooms _ _ r).
 pose(span:=and_right _ _ _ (and_left _ _ _ site));pose(rest:=and_right _ _ _ site);pose(mark:=and_left _ _ _ rest);
 pose(out:=and_left _ _ _ (and_right _ _ _ rest));pose(last:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rest))).
 pose(a:=ArithmeticFusedOccurrenceCopySpineLocate.address_room _ _ _ _ _ _ _ r site).
 assert(old:derives G(Le(app f x)B))by(eapply transitive;[eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact span]|exact(ground 0 ltac:(lia))]).
 pose(m:=transitive _ _ _ _ mark(ground 1 ltac:(lia)));pose(v:=transitive _ _ _ _ out(ground 2 ltac:(lia)));pose(w:=transitive _ _ _ _ last(ground 3 ltac:(lia))).
 destruct(ArithmeticFusedOccurrenceCopyPositionTrack.raw_parts G ArithmeticBinaryConstructors.AppNode f x B old)as [fb xb].
 destruct(ArithmeticFusedOccurrenceCopyPositionTrack.raw_parts G ArithmeticBinaryConstructors.AppNode uf ux B v)as [ub vb].
 destruct(ArithmeticFusedOccurrenceCopyPositionTrack.fields G ArithmeticBinaryConstructors.AppNode(o 5)Zero bl br B w)as [[[j _]lb]rb].
 assert(troom:derives G(Le T(e 17)))by(rewrite hx;eapply ArithmeticDiscreteOrder.reflects;exact(ArithmeticCheckerFacts.field_bound _ _ _ _ _ 3 hdr)).
 assert(uroom:derives G(Le(pi(o 0)(o 1))(e 17)))by(rewrite hx;eapply ArithmeticDiscreteOrder.reflects;exact(ArithmeticCheckerFacts.field_bound _ _ _ _ _ 3 left)).
 intros i I;unfold width;do 11(destruct i as [|i];[eapply transitive;first[exact a|exact fb|exact xb|exact m|exact ub|exact vb|exact lb|exact rb|exact j|exact troom|exact uroom|apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]|]);lia.
Defined.
Definition collect G X e(r:data G e)(base:source e X):ArithmeticFusedOccurrenceCopySpineLocate.captured G motive X e.
Proof.
 intros J g z Y mv ez ey f x T o uf ux bl br b frame declaration selected at0;destruct base as [[hs hb]ht].
 assert(S:source z Y)by(unfold source;rewrite(ez 17),(ez 18),(ez 19),hs,hb,ht,ey,ArithmeticFusedSelectedTypedMark.size_ren;repeat split;reflexivity).
 pose(rr0:=ArithmeticFusedOccurrenceCopySpineLocate.transfer _ _ _ _ _ mv ez r).
 destruct frame as [origin left right lcp rcp header joined];pose(rooms:=limits J z Y b f x T o uf ux bl br rr0 S at0 header left).
 pose(s0:=fun i=>nth i[b;f;x;T;label o;uf;ux;bl;br;o 5;pi(o 0)(o 1)]Zero).
 eapply(ArithmeticFusedOccurrenceCopySpineCapture.store J z s0 rooms).
 destruct S as [[s17 s18]s19];unfold ArithmeticFusedOccurrenceCopySpineCapture.point.
 rewrite s17,s18,s19;apply and_intro;[exact at0|apply and_intro;[exact header|apply and_intro;[exact joined|exact selected]]].
Defined.
Theorem discover G X e t T l u a b(r:data G e)(source0:source e X)(checked:derives G(ready X))(mark:derives G(chart X(e 0)))(machine:derives G(cm(box e)))
 (app0:derives G(ArithmeticFusedSelectedSpineSyntax.app_head t))(old:derives G(signed X(e 0)(e 1)(e 2)t T l))(copy:derives G(step(box e)(e 3)(e 4)(e 5)t l u a))
 (at0:derives G(pos e b t l u a)):derives G(Or(inert(e 16)u)(found e)).
Proof. exact(ArithmeticFusedOccurrenceCopySpineLocate.locate G motive X e t T l u a b r checked mark machine(collect G X e r source0)app0 old copy at0). Qed.
End ArithmeticFusedOccurrenceCopySpineArrival.
Print Assumptions ArithmeticFusedOccurrenceCopySpineArrival.discover.
