(** A real call with a signed product-typed operand returning a neutral
    admits every copied operator price. A lambda result at this operand
    came from a literal original lambda on the same pass. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticUniformSweepBetaSource ArithmeticUniformSweepProvenance ArithmeticUniformRankedNodes ArithmeticRankedRedexProgram ArithmeticRankedCompactRows
 ArithmeticLiftedPassRows ArithmeticLiftedPassEdges ArithmeticLiftedPassStorage ArithmeticDevelopedLambdaFlow ArithmeticOccurrenceCopyDescent ArithmeticSelectedStampLeaves ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMark
 ArithmeticFusedOccurrenceCopyActiveLayer ArithmeticFusedOccurrenceCopySpineGenerated ArithmeticFusedOccurrenceCopySpineNeutralSource ArithmeticFusedOccurrenceCopySpineSourceCaller
 ArithmeticFusedOccurrenceCopyOperatorView ArithmeticFusedOccurrenceCopyOperatorCases ArithmeticFusedOccurrenceCopySpineDemand ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedOccurrenceCopySpineRegistered
 ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopySweep ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedSelectedOrigins ArithmeticFusedOccurrenceCopyHead.
Module ArithmeticFusedOccurrenceCopySpineNeutralFiring.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram.
Local Abbreviation fs:=(nat->term). Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi). Local Abbreviation sel:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation table:=ArithmeticFusedSelectedTypedMarkTable.model. Local Abbreviation row:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation carrier:=ArithmeticFusedOccurrenceCopySpineDemand.carrier.
Local Abbreviation eligible:=ArithmeticFusedOccurrenceCopySpineDemand.eligible. Local Abbreviation grant:=ArithmeticFusedOccurrenceCopySpineDemand.motive. Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive.
Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready. Local Abbreviation pass:=ArithmeticLiftedPassRows.edge. Local Abbreviation loc:=ArithmeticFusedOccurrenceCopyActiveLayer.location.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation mark:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation call:=ArithmeticUniformSweepProvenance.call.
Local Abbreviation lex:=ArithmeticFusedSelectedOrigins.motive. Local Abbreviation full Q:=(ArithmeticFusedOccurrenceCopyDeep.observed lex Q).
Local Abbreviation core Q:=(ArithmeticFusedOccurrenceCopySweep.enrich(ArithmeticFusedOccurrenceCopyMotive.linked(ArithmeticFusedOccurrenceCopyDeep.nested lex Q)Q)).
Theorem signed_result G X Z D a b p q n t l u m(M:derives G(sel X))(S:derives G(table X Z))(R:derives G(row X Z n D t(pi a b)l))
 (F:derives G(ready p q))(E:derives G(pass p n t l u m)):derives G(Iff(shape true t)(shape true u)).
Proof.
 pose(operand:=ArithmeticLiftedPassRows.field G p n t l u m 1 E).
 apply and_intro;apply imp_intro.
 - eapply ArithmeticDevelopedLambdaFlow.sweep;[apply under;do 3 eapply and_right;exact F|apply under;exact E|apply here].
 - eapply or_elim;[apply under;exact(classical G(shape true t))|apply here|apply false_elim].
   pose(K:=Not(shape true t)::shape true u::G);eapply imp_elim;[eapply(ArithmeticFusedOccurrenceCopySpineClosed.no_lambda K(carrier p)u)|apply under,here].
   eapply(ArithmeticFusedOccurrenceCopySpineRegistered.sweep K p q n t l u m);[do 2 apply under;exact F|do 2 apply under;exact E|].
   eapply ArithmeticFusedOccurrenceCopySpineNeutralSource.neutral;[do 2 apply under;exact M|do 2 apply under;exact S|do 2 apply under;exact R|do 2 apply under;exact operand|apply here].
Qed.
Theorem active G Q X Z C T Y W D a b p cb P q s r old d v z f x j i fl xl cap fg fh xg xh k y l g
 (F:frame G p old s d r P)(M:derives G(cm cb))(L:loc G(fixed(grant Q))p cb P s r false v z f x j i fl xl cap fg fh xg xh k y l g)
 (R:derives G(ready p q))(A:derives G(call(full(fixed(grant Q)))p d old s r))
 (source:derives G(sel X))(chart:derives G(table X Z))(signed:derives G(row X Z(Succ(z 1))C(app f x)T(mark j fl xl)))
 (previous:derives G(sel Y))(args:derives G(table Y W))(right:derives G(row Y W(s 1)D(s 3)(pi a b)(s 5)))(neutral:derives G(Not(shape true(r 6)))):
 ArithmeticFusedOccurrenceCopyActiveLayer.route G(fixed(grant Q))p false v z f x j i fl xl xg.
Proof.
 pose(cell:=ArithmeticFusedOccurrenceCopyOperatorCases.from_application G(grant Q)p cb P s r old d v z f x j i fl xl cap fg fh xg xh k y l g F M L).
 pose(oldrow:=ArithmeticFusedOccurrenceCopyOperatorView.previous _ _ _ _ _ _ _ _ _ cell);pose(fits:=transitive G _ _ _ (ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ 2 oldrow)(ArithmeticLiftedPassRows.rank_room G p)).
 pose(decl:=ArithmeticFusedOccurrenceCopySpineSourceCaller.operator G X Z(Succ(z 1))C(carrier p)f x T(mark j fl xl)source chart fits signed).
 pose(edge:=and_right _ _ _ (ArithmeticLiftedPassEdges.children G(core(fixed(grant Q)))p d(Application old)s _ _ _ _ _ _ A)).
 pose(operand:=ArithmeticLiftedPassRows.field G p(s 1)(s 3)(s 5)(r 6)(r 7)1 edge).
 eapply(ArithmeticFusedOccurrenceCopySpineGenerated.at_application G Q p cb P q s r old d v z f x j i fl xl cap fg fh xg xh k y l g F M L R A).
 - exact(ArithmeticFusedOccurrenceCopySpineNeutralSource.from_declaration G X(Succ(z 1))C(carrier p)f fits decl).
 - eapply(ArithmeticFusedOccurrenceCopySpineNeutralSource.neutral G Y W(s 1)D(s 3)a b(s 5)(carrier p)previous args right operand).
   apply imp_intro;eapply imp_elim;[apply under;exact neutral|eapply ArithmeticDevelopedLambdaFlow.sweep;[apply under;do 3 eapply and_right;exact R|apply under;exact edge|apply here]].
Qed.
End ArithmeticFusedOccurrenceCopySpineNeutralFiring.
Print Assumptions ArithmeticFusedOccurrenceCopySpineNeutralFiring.active.
