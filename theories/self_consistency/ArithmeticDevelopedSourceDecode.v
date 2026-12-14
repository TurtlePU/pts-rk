(** Recover the original constant books and their source charts after an
    arbitrary object substitution at a generated call. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDigitSubstitution
 ArithmeticFiniteSetActions ArithmeticGroundHornSyntax ArithmeticCallSyntax ArithmeticLeastModelSubstitution ArithmeticSelectedStampWitness ArithmeticOffsetSubstitutionSetup
 ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMarkQuery ArithmeticFusedSelectedTypedMarkWitness ArithmeticFusedSelectedPath
 ArithmeticFusedSelectedIndexedFinite ArithmeticFusedSelectedIndexedTable ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryPolicy ArithmeticFusedSelectedQuery
 ArithmeticFusedPathDeclarationVariableLaw ArithmeticDevelopedSourceChecks ArithmeticDevelopedSourcePolicy ArithmeticUniformSweepSite ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedSourceDecode.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation st:=subst_term. Local Abbreviation sx:=ArithmeticSelectedStampWitness.sub. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation sp:=ArithmeticOffsetSubstitutionSetup.subst_parameters. Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation width:=ArithmeticFusedSelectedQuerySource.width. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap.
Local Abbreviation book:=ArithmeticFusedSelectedIndexedTable.book. Local Abbreviation aux:=ArithmeticFusedSelectedTypedMarkQuery.book. Local Abbreviation graph:=ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation rho:=ArithmeticFusedSelectedQueryPolicy.env. Local Abbreviation facts:=ArithmeticDevelopedSourcePolicy.facts. Local Abbreviation template:=ArithmeticDevelopedSourcePolicy.template.
Local Abbreviation permit:=ArithmeticDevelopedSourcePolicy.permission. Local Abbreviation allowed:=ArithmeticUniformSweepSite.allowed.
Lemma lifted X f:sx(lift_subst f)(rx S X)=rx S(sx f X).
Proof. exact(ArithmeticSelectedStampWitness.sub_lift X 1 f). Qed.
Lemma cap_sub X w f:st f(cap X w)=cap(sx f X)(ss f w).
Proof. unfold cap,ArithmeticFusedSelectedQuery.code;rewrite ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma index_sub X Z P w Q f:subst_formula f(book X Z P w Q)=book(sx f X)(st f Z)(sp f P)(ss f w)(st f Q).
Proof.
 unfold book,ArithmeticFusedSelectedIndexedFinite.book;rewrite ArithmeticFiniteSetActions.realizes_subst;cbn[subst_term];rewrite cap_sub;f_equal.
 unfold ArithmeticFusedSelectedIndexedFinite.predicate;rewrite ArithmeticFusedSelectedIndexedFinite.value_sub,lifted,ArithmeticDigitSubstitution.lift_shift,ArithmeticOffsetSubstitutionSetup.parameters_lift.
 apply ArithmeticFusedSelectedIndexedFinite.value_ext;intro j;apply ArithmeticDigitSubstitution.lift_shift.
Qed.
Lemma aux_sub X Z w U f:subst_formula f(aux X Z w U)=aux(sx f X)(st f Z)(ss f w)(st f U).
Proof. unfold aux;rewrite ArithmeticFiniteSetActions.realizes_subst;cbn[subst_term];rewrite cap_sub;f_equal.
 unfold ArithmeticFusedSelectedTypedMarkQuery.predicate;rewrite ArithmeticFusedSelectedTypedMarkQuery.value_sub,lifted,ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma graph_sub X Z f:subst_formula f(graph X Z)=graph(sx f X)(st f Z).
Proof. unfold graph;rewrite ArithmeticLeastModelSubstitution.least_subst;unfold ArithmeticFusedSelectedTypedMarkTable.operator,ArithmeticFusedSelectedTypedMark.size;
 rewrite ArithmeticFusedSelectedTypedMarkTable.relation_sub,lifted;cbn[subst_term];rewrite ArithmeticFusedSelectedTypedMark.key_sub;reflexivity. Qed.
Lemma facts_sub X Z P w Q U D V T oh th f:subst_formula f(facts X Z P w Q U D V T oh th)=facts(sx f X)(st f Z)(sp f P)(ss f w)(st f Q)(st f U)(st f D)(st f V)(st f T)(st f oh)(st f th).
Proof. unfold facts;cbn[subst_formula];rewrite ArithmeticFusedPathDeclarationVariableLaw.law_sub,ArithmeticDevelopedSourceChecks.checker_sub,ArithmeticDevelopedSourceChecks.funded_sub,ArithmeticDevelopedSourceChecks.models_sub,ArithmeticFusedSelectedPath.model_sub,index_sub,aux_sub,graph_sub,!ArithmeticFusedSelectedTypedMarkWitness.signed_sub.
 unfold ArithmeticFusedSelectedPath.capacity,ArithmeticFusedSelectedPath.key;rewrite ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Theorem at_site G X Z P w base Q U D V T oh th p q (R:derives G(allowed(permit X Z P w base Q U D V T oh th)p q))(f:=rho p):
 derives G(And(Eq(p 29)(st f Q))(And(Eq(p 30)(cap(sx f X)(ss f w)))(And(Eq(p 31)(st f U))
 (facts(sx f X)(st f Z)(sp f P)(ss f w)(st f Q)(st f U)(st f D)(st f V)(st f T)(st f oh)(st f th))))).
Proof.
 pose proof(ArithmeticFusedSelectedQueryPolicy.recover G _ _ _ p q R)as A.
 change(derives G(And(Eq(p 29)(st f Q))(And(Eq(p 30)(st f(cap X w)))(And(Eq(p 31)(st f U))(subst_formula f(facts X Z P w Q U D V T oh th))))))in A.
 rewrite facts_sub,cap_sub in A;exact A.
Qed.
End ArithmeticDevelopedSourceDecode.
Print Assumptions ArithmeticDevelopedSourceDecode.at_site.
