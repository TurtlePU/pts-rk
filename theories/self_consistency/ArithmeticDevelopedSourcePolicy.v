(** A permission for later generated calls contains the two exact query
    books, their original path, and both recursively signed source rows.
    The observer valuation interprets that same certificate at later sites. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDevelopedSourceChecks ArithmeticFusedPathDeclarationVariableLaw ArithmeticHereditaryNormalSetup ArithmeticFusedSelectedPathStart ArithmeticFiniteSets ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticLeastModelSubstitution ArithmeticRelativeHornSyntax
 ArithmeticFusedSelectedQueryPolicy ArithmeticFusedSelectedQuery ArithmeticFusedSelectedOperandStart ArithmeticFusedSelectedQuerySource
 ArithmeticFusedSelectedIndexedFinite ArithmeticFusedSelectedIndexedQuery ArithmeticFusedSelectedIndexedTable ArithmeticFusedSelectedTypedMarkQuery
 ArithmeticFusedSelectedPath ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMarkWitness ArithmeticSelectedStampWitness ArithmeticSelectedDeclarations ArithmeticRankStampWitness
 ArithmeticFusedSelectedIndexedSupply ArithmeticFusedSelectedIndexedInitialize ArithmeticUniformSweepSite.
Module ArithmeticDevelopedSourcePolicy.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation fs:=(nat->term). Local Abbreviation width:=ArithmeticFusedSelectedQuerySource.width. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap.
Local Abbreviation path X w:=(ArithmeticFusedSelectedPath.model(ArithmeticFusedSelectedPath.capacity(width X w))(w 14)).
Local Abbreviation book:=ArithmeticFusedSelectedIndexedTable.book. Local Abbreviation aux:=ArithmeticFusedSelectedTypedMarkQuery.book.
Local Abbreviation graph:=ArithmeticFusedSelectedTypedMarkTable.model. Local Abbreviation signed:=ArithmeticFusedSelectedTypedMarkWitness.signed.
Local Abbreviation origin:=ArithmeticFusedSelectedIndexedInitialize.origin. Local Abbreviation observer:=ArithmeticFusedSelectedIndexedSupply.observer.
Local Abbreviation cond:=ArithmeticFusedSelectedQueryPolicy.gate. Local Abbreviation allowed:=ArithmeticUniformSweepSite.allowed.
Definition facts X Z P (w:fs) Q U D V T oh th:=And(ArithmeticFusedPathDeclarationVariableLaw.law X w)(And(ArithmeticHereditaryNormalSetup.conditions(ArithmeticSelectedStampWitness.obs X))(And(ArithmeticFusedSelectedPathStart.funded X P w)(And(ArithmeticDevelopedSourceChecks.models X w)(And(path X w)(And(book X Z P w Q)(And(aux X Z w U)
 (And(graph X Z)(And(signed X Z(w 3)D(w 5)V(w 7)(w 6)oh)(signed X Z(w 0)(w 1)(w 12)T Zero(w 13)th))))))))).
Lemma signed_bound X Z n D t T g l h:bounded(signed X Z n D t T g l h).
Proof. unfold signed;apply bounded_and;[|apply ArithmeticCheckerFacts.fact_bounded].
 unfold ArithmeticSelectedStampWitness.payload,ArithmeticRankStampWitness.payload,ArithmeticSelectedStampWitness.all_selected,ArithmeticSelectedStampWitness.point;
 repeat first[apply ArithmeticSelectedDeclarations.tracks_bounded|apply ArithmeticCheckerFacts.fact_bounded|apply ArithmeticBoundedQuantifierBlocks.alls_bounded|constructor]. Qed.
Lemma bound X Z P w Q U D V T oh th:bounded(facts X Z P w Q U D V T oh th).
Proof.
 unfold facts;apply bounded_and;[apply ArithmeticFusedPathDeclarationVariableLaw.law_bounded|];apply bounded_and;[apply ArithmeticDevelopedSourceChecks.checker_bound|apply bounded_and;[apply ArithmeticDevelopedSourceChecks.funded_bound|apply bounded_and;[apply ArithmeticDevelopedSourceChecks.models_bound|]]].
 apply bounded_and;[apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticRelativeHornSyntax.operator_bounded|].
 apply bounded_and;[apply ArithmeticFiniteSets.realizes_bounded,ArithmeticBoundedQuantifierBlocks.exists_bounded,ArithmeticFusedSelectedIndexedQuery.matrix_bounded|].
 apply bounded_and;[apply ArithmeticFiniteSets.realizes_bounded,ArithmeticBoundedQuantifierBlocks.exists_bounded,ArithmeticFusedSelectedTypedMarkQuery.matrix_bounded|].
 apply bounded_and;[apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticFusedSelectedTypedMarkTable.bound|apply bounded_and;apply signed_bound].
Qed.
Definition template base Q U V:=ArithmeticFusedSelectedOperandStart.put(ArithmeticFusedSelectedQuery.store base Q V)U.
Definition permission X Z P w base Q U D V T oh th:=cond(facts X Z P w Q U D V T oh th)(template base Q U(cap X w))(bound X Z P w Q U D V T oh th).
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let v:=constr:(and_right _ _ _ H)in get v].
Theorem install G X Z P w base Q U D V T y m d oh th g h q (o:=observer base Q U(cap X w))
 (Y:derives G(path X w))(F:derives G(ArithmeticFusedSelectedPathStart.funded X P w))(B:derives G(book X Z P w Q))(A:derives G(aux X Z w U))(I:derives G(origin X Z w o D V T y m d oh th g h))(law:derives G(ArithmeticFusedPathDeclarationVariableLaw.law X w)):
 derives G(allowed(permission X Z P w base Q U D V T oh th)o q).
Proof. apply ArithmeticFusedSelectedQueryPolicy.install;unfold facts;apply and_intro;[exact law|];apply and_intro;[eapply and_left;eapply and_left;exact I|apply and_intro;[exact F|apply and_intro;[|]]].
 - pose(mx:=and_left _ _ _ I);unfold ArithmeticDevelopedSourceChecks.models;apply and_intro;[eapply and_left;eapply and_right;exact mx|apply and_intro;[eapply and_left;eapply and_left;do 2 eapply and_right;exact mx|get I]].
 -
 apply and_intro;[exact Y|apply and_intro;[exact B|apply and_intro;[exact A|]]].
 apply and_intro;[get I|apply and_intro;get I]. Qed.
End ArithmeticDevelopedSourcePolicy.
Print Assumptions ArithmeticDevelopedSourcePolicy.install.
