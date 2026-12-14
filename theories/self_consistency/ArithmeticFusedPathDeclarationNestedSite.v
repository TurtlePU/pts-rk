(** The stored endpoint permission funds the actual lambda component
    comparison after the generated site's object-language substitution. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticCheckerProgram
 ArithmeticDevelopedSourceChecks ArithmeticDevelopedSourcePolicy ArithmeticDevelopedSourceDecode ArithmeticFusedSelectedQueryPolicy
 ArithmeticFusedSelectedIndexedQuery ArithmeticFusedPathDeclarationNestedBook ArithmeticFusedPathDeclarationImmediatePrice ArithmeticFusedOccurrenceCopyInterface ArithmeticUniformRankedNodes
 ArithmeticUniformSweepSite ArithmeticRankedRedexCases ArithmeticSelectedStampWitness ArithmeticOffsetSubstitutionSetup ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedPathDeclarationNestedSite.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation st:=subst_term. Local Abbreviation sx:=ArithmeticSelectedStampWitness.sub. Local Abbreviation sp:=ArithmeticOffsetSubstitutionSetup.subst_parameters.
Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub. Local Abbreviation env:=ArithmeticFusedSelectedQueryPolicy.env.
Local Abbreviation allow:=ArithmeticUniformSweepSite.allowed. Local Abbreviation permit:=ArithmeticDevelopedSourcePolicy.permission.
Local Abbreviation matrix:=ArithmeticFusedSelectedIndexedQuery.matrix. Local Abbreviation read0:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation model:=ArithmeticRankedRedexCases.model_at. Local Abbreviation rank:=ArithmeticRankedRedexCases.entry.
Local Abbreviation lam:=(binary TLam).
Local Ltac get h:=first[exact h|exact(and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h)in get z].
Theorem at_site G X Z P w base Q U D V T oh th p q k s L t d g h (f:=env p)
 (source:derives G(allow(permit X Z P w base Q U D V T oh th)p q))(mp:derives G(model(pars p)))
 (query:derives G(matrix(sx f X)(st f Z)(sp f P)(ss f w)k s))(head:derives G(Eq(s 6)(lam L t)))
 (physical:derives G(rank(pars p)d(s 4)(s 8)(s 9)g h)):
 derives G(read0(pars p)(s 4)(s 8)(s 9)(s 13)(s 15)).
Proof.
 pose(decoded:=ArithmeticDevelopedSourceDecode.at_site G X Z P w base Q U D V T oh th p q source).
 pose(facts:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ decoded))).
 assert(models:derives G(ArithmeticDevelopedSourceChecks.models(sx f X)(ss f w)))by(get facts).
 eapply(ArithmeticFusedPathDeclarationNestedBook.from_source G(sx f X)(st f Z)(sp f P)(ss f w)p(st f D)(st f V)(st f oh)k s L t d g h);
 first[exact mp|exact query|exact head|exact physical|get facts|get models].
Qed.
Theorem immediate G X Z P w base Q U D V T oh th p q k s L t d g h (f:=env p)
 (source:derives G(allow(permit X Z P w base Q U D V T oh th)p q))(mp:derives G(model(pars p)))
 (query:derives G(matrix(sx f X)(st f Z)(sp f P)(ss f w)k s))(head:derives G(Eq(s 8)(lam L t)))
 (physical:derives G(rank(pars p)d(s 4)(s 8)(s 9)g h)):
 derives G(read0(pars p)(s 4)(s 8)(s 9)(s 13)(s 15)).
Proof.
 pose(decoded:=ArithmeticDevelopedSourceDecode.at_site G X Z P w base Q U D V T oh th p q source).
 pose(facts:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ decoded))).
 assert(models:derives G(ArithmeticDevelopedSourceChecks.models(sx f X)(ss f w)))by(get facts).
 eapply(ArithmeticFusedPathDeclarationImmediatePrice.at_matrix G(sx f X)(st f Z)(sp f P)(ss f w)p(st f D)(st f V)(st f oh)k s L t d g h);
 first[exact mp|exact query|exact head|exact physical|get facts|get models].
Qed.
End ArithmeticFusedPathDeclarationNestedSite.
Print Assumptions ArithmeticFusedPathDeclarationNestedSite.at_site.
Print Assumptions ArithmeticFusedPathDeclarationNestedSite.immediate.
