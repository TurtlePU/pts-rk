(** Seed the previous operand's true response when its original typed
    term is a literal lambda. The same chosen stamp is consumed by the
    real right-child pass, even if the body changes during that pass. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedLambdaBody ArithmeticFusedZeroHead ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticUniformRankedNodes
 ArithmeticLambdaGradeDecoration ArithmeticLambdaClassifierComponents ArithmeticTypedSourceProductTyping ArithmeticSelectedStampLeaves ArithmeticSelectedStampWitness
 ArithmeticSelectedDeclarationHead ArithmeticSelectedLambdaComparison ArithmeticUniformStampObservers ArithmeticUniformSweepProvenance ArithmeticUniformSweepBetaSource
 ArithmeticFusedOccurrenceCopySweep ArithmeticFusedOccurrenceCopyRoot ArithmeticFusedOccurrenceCopyInterface ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedQueryOperand.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation label:=ArithmeticLambdaGradeDecoration.marked. Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation fr S1 X:=(ArithmeticSelectedDeclarationHead.inputs S1(prefixes X)(obs X)).
Local Abbreviation typed:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation comp:=ArithmeticTypedSourceProductTyping.components. Local Abbreviation num P c i:=(ArithmeticCheckerFacts.fact (syntax_table P)(Succ(syntax_bound P)) Natural[c;i]).
Local Abbreviation read:=ArithmeticFusedOccurrenceCopyInterface.reading. Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation known:=ArithmeticUniformSweepProvenance.call.
Local Abbreviation observed:=ArithmeticFusedOccurrenceCopySweep.decorated. Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame.
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let V:=constr:(and_right _ _ _ H) in field V].
Theorem seed G X S1 n D ann body A B c cv a i b j result (M:derives G(ready X))(F:derives G(fr S1 X))
 (N:derives G(norm(obs X)n(lam ann body)))(T:derives G(typed(obs X)n D (lam ann body)(pi A B)))
 (N0:derives G(num(obs X)c cv))(Q:derives G(comp(obs X)n D A B cv a i b j))
 (go:forall J f al ah bl bh,mv G J f->derives J(Eq(rn f ann)(rn f A))->
  derives J(label(ren f X)(rn f n)(rn f D)(rn f A)(rn f body)(rn f cv)(rn f i)(rn f j) al ah bl bh)->
  derives J(read(src(ren f X))(rn f n)(lam(rn f ann)(rn f body))(bind(rn f cv)(rn f i)al bl)(rn f i)(rn f j))->derives J(rename_formula f result)):derives G result.
Proof.
 pose (P:=obs X);pose (mp:=and_left _ _ _ M).
 pose (na:=ArithmeticFusedZeroHead.first G P ArithmeticBinaryConstructors.LamNode n ann body mp N).
 pose (nb:=ArithmeticFusedZeroHead.second G P ArithmeticBinaryConstructors.LamNode n ann body mp N).
 pose (res:=ArithmeticTypedLambdaBody.body G _ _ _ _ n D ann body A B (normal_model _ _ mp)na T).
 pose (ea:=and_left _ _ _ res);pose (eq:=ArithmeticBinaryConstructors.binary_equal G TLam ann body A body ea (eq_reflexivity _ _)).
 assert (old:derives G(ArithmeticLambdaGradeDecoration.typed X n D A body B c cv a i b j)).
 { apply and_intro;[exact N0|apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact T];eqs|apply and_intro;[exact Q|apply and_intro;[eapply and_right;exact res|exact nb]]]]. }
 eapply (ArithmeticLambdaGradeDecoration.construct G X S1 n D A body B c cv a i b j result M F old).
 intros J f al ah bl bh m mark;eapply (go J f al ah bl bh m (m _ ea)mark).
 eapply (ArithmeticFusedOccurrenceCopyRoot.point J true);[|apply eq_reflexivity|exact (ArithmeticFusedOccurrenceCopyInterface.original _ _ _ _ _ _ _ _ _ _ _ _ _ mark)].
 apply ArithmeticBinaryConstructors.binary_equal;[exact (m _ ea)|apply eq_reflexivity].
Qed.
Theorem at_previous_operand G X p n D A body cv i j al ah bl bh A0 old (s r:fs) d P
 (M:derives G(ready X))(L:derives G(label X n D A body cv i j al ah bl bh))
 (V:derives G(known(observed A0)p d old s r))(F:frame G p old s d r P)
 (term0:derives G(Eq(s 3)(lam A body)))(stamp0:derives G(Eq(s 5)(bind cv i al bl))):
 derives G(read(pars p)(s 1)(r 6)(r 7)i j).
Proof.
 pose (original:=ArithmeticFusedOccurrenceCopyInterface.original _ _ _ _ _ _ _ _ _ _ _ _ _ L).
 pose (physical:=ArithmeticFusedOccurrenceCopyRoot.point G true (src X)n(lam A body)(bind cv i al bl)(s 3)(s 5)i j term0 stamp0 original).
 eapply (ArithmeticFusedOccurrenceCopyInterface.sweep G (src X)p n (s 1)(s 3)(s 5)(r 6)(r 7)i j);
 [unfold src,ArithmeticRankedRedexCases.model_at;field M|exact (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F)|exact physical|eapply and_right;exact (ArithmeticFusedOccurrenceCopySweep.inputs _ _ _ _ _ _ _ V)].
Qed.
End ArithmeticFusedSelectedQueryOperand.
Print Assumptions ArithmeticFusedSelectedQueryOperand.seed.
Print Assumptions ArithmeticFusedSelectedQueryOperand.at_previous_operand.
