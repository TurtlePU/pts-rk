(** Feed the synchronized source offer into the physical firing rule.
    The caller's two grades are recovered from the original guarded
    copy, including when its operand is the selected variable. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness
 ArithmeticSelectedStampStorage ArithmeticSelectedStampLeaves ArithmeticSelectedStampProgram ArithmeticSelectedStampViews ArithmeticSelectedLambdaComparison
 ArithmeticRankedOccurrenceInduction ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticUniformRankedNodes ArithmeticUniformSweepSite ArithmeticUniformStampObservers
 ArithmeticOccurrenceCopyDescent ArithmeticOriginalApplicationOccurrences ArithmeticApplicationGradeDecoration ArithmeticFusedSymbolicGuardedCopyGrade
 ArithmeticFusedSelectedSpineRows ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedApplication ArithmeticFusedSelectedQuery
 ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryCopy ArithmeticFusedSelectedQueryTable ArithmeticFusedOccurrenceCopyOffers ArithmeticFusedOccurrenceCopyRequests.
Module ArithmeticFusedSelectedQuerySite.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation app:=(binary TApp). Local Abbreviation stamp:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation label:=ArithmeticFusedSelectedApplication.label. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation row:=ArithmeticFusedSelectedSpineSyntax.row. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation select:=ArithmeticSelectedStampStorage.sel. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation bk:=ArithmeticFusedSelectedQueryTable.book. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap.
Local Abbreviation copying:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation checked:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation model:=ArithmeticRankedRedexCases.model_at. Local Abbreviation entry:=ArithmeticRankedRedexCases.entry.
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation app_rule:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation Q:=ArithmeticFusedSelectedQuery.motive. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let V:=constr:(and_right _ _ _ H) in field V].
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition fields fn x T o (s:fs) (k:nat):=match k with 17=>s 2|18=>s 3|19=>s 4|20=>s 5|21=>s 10|_=>ArithmeticFusedSelectedSpineRows.cells fn x T o k end.
Section AtSite.
Context (G:list formula)(X:settings)(w p q prev s o:fs)(fn x T d u replCap replN replFlag:term)(old:bool)
 (A:ArithmeticRankedOccurrenceInduction.motive)(M:derives G(ready X))(I:derives G(bk X w(p 29)))(size:p 30=cap X w)
 (local:derives G(Eq(w 3)(s 1)))(origin:derives G(orig X (w 0)(w 1)fn x T o))
 (present:derives G(row X (w 2)(app fn x)T(label o)))
 (selected:derives G(select (obs X)(selections X)(w 0)(w 4)(app fn x)(label o)(w 7)))
 (C:derives G(checked (box w)))(V:derives G(model prev))(repl:derives G(entry prev replCap replN (w 5)(w 6)(w 7)replFlag))
 (image:derives G(copying (box w)(w 4)(w 5)(w 6)(app fn x)(label o)(app(s 2)(s 3))(stamp(s 10)(s 4)(s 5))))
 (S:site G A p q d(app_rule old)s u).
Definition source:derives G(ArithmeticFusedSelectedQuerySource.source X w(fields fn x T o s)).
Proof. apply and_intro;[exact present|apply and_intro;[exact origin|apply and_intro;assumption]]. Defined.
Definition prices:derives G(And(Eq (o 3)(s 7))(Eq (o 5)(s 10))).
Proof.
 pose (Y:=obs X);pose (marks:=and_right _ _ _ (and_right _ _ _ origin)).
 pose (children:=ArithmeticOccurrenceCopyDescent.application G (box w)(w 4)(w 5)(w 6)fn x (o 10)(o 12)(o 5)(s 2)(s 3)(s 4)(s 5)(s 10) C image).
 pose (sm:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ M)))).
 pose (guard:=ArithmeticSelectedStampViews.application G (ArithmeticSelectedStampStorage.size Y)(selections X)(syntax_bound Y)(syntax_table Y)(w 0)(w 4)
 fn x (o 10)(o 12)(o 5)(w 7) sm selected).
 pose (models:=and_left _ _ _ (ArithmeticUniformSweepSite.supplied0 S)).
 apply and_intro;[|eapply and_left;exact children].
 eapply (ArithmeticFusedSymbolicGuardedCopyGrade.copy G (src X)Zero (w 0) x (o 12)(o 3)(o 13)prev replCap replN (w 5)(w 6)(w 7)replFlag
  (pars p)(s 0)(s 1)(s 3)(s 5)(s 7)(s 8)(box w)(w 4)(ArithmeticSelectedStampStorage.size Y)(selections X)(syntax_bound Y)(syntax_table Y)(w 0)).
 - unfold src,model;field M.
 - eapply and_left;eapply and_right;eapply and_left;do 3 eapply and_right;exact marks.
 - exact V.
 - exact repl.
 - field models.
 - exact (snd(ArithmeticUniformSweepSite.checked S)).
 - exact C.
 - do 2 eapply and_right;exact children.
 - exact (original_model G Y (and_left _ _ _ M)).
 - exact sm.
 - eapply and_right;exact guard.
Defined.
Theorem keys:derives G(And(key Q true p (s 1)(s 2)(s 4)(s 7)(s 10))
 (key Q false p (s 1)(app(s 2)(s 3))(stamp(s 10)(s 4)(s 5))(s 7)(s 10))).
Proof.
 pose (pair:=ArithmeticFusedSelectedQueryCopy.both G X w p (fields fn x T o s) I size source).
 pose (domain:=and_left _ _ _ prices);pose (cod:=and_right _ _ _ prices).
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ pair)]|eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ pair)]];eqs.
Qed.
Theorem offer:derives G(ArithmeticFusedOccurrenceCopyOffers.offers Q p (s 1)(app(s 2)(s 3))(stamp(s 10)(s 4)(s 5))).
Proof. exact (ArithmeticFusedOccurrenceCopyOffers.at_input G Q A p q d old s u S (and_left _ _ _ keys)). Qed.
End AtSite.
End ArithmeticFusedSelectedQuerySite.
Print Assumptions ArithmeticFusedSelectedQuerySite.offer.
