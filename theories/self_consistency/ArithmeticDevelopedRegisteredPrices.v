(** Propagate a caller's genuine price query through the exact registered
    parent sweep. The return may be any term. A single finite separation
    for each pair is shared by all firings in that observer. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticRankedCompactRows ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformSweepNodeFrame
 ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance ArithmeticUniformSweepBeta ArithmeticUniformSweepBetaSource ArithmeticUniformContractumSupply
 ArithmeticLiftedPassBeta ArithmeticLiftedPassRows ArithmeticLiftedPassEdges ArithmeticLiftedPassInvariant ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopySweep ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedSelectedOrigins
 ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyQuerySpan ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticDevelopedQuerySafety
 ArithmeticDevelopedObservedNode ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedRegisteredPrices.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticRankedRedexCases.ArithmeticRankedRedexCases
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation swept:=ArithmeticLiftedPassRows.edge. Local Abbreviation row:=ArithmeticUniformStampObservers.row.
Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive. Local Abbreviation lex:=ArithmeticFusedSelectedOrigins.motive.
Local Abbreviation observed Q:=(ArithmeticFusedOccurrenceCopyDeep.observed lex Q).
Local Abbreviation core Q:=(ArithmeticFusedOccurrenceCopySweep.enrich(ArithmeticFusedOccurrenceCopyMotive.linked(ArithmeticFusedOccurrenceCopyDeep.nested lex Q)Q)).
Local Abbreviation answers:=ArithmeticFusedOccurrenceCopyMotive.answers. Local Abbreviation cert:=ArithmeticDevelopedQuerySafety.certificate.
Local Abbreviation app:=ArithmeticUniformSweepBetaSource.app. Local Abbreviation label:=ArithmeticUniformSweepBetaSource.label.
Definition certificates G Q p:=forall J f i j,ext G J f->derives J(Le i(rank(ren f p)))->derives J(Le j(rank(ren f p)))->derives J(cert Q(ren f p)i j).
Theorem across G Q p n t l u a d g h e v z (old:derives G(row p d n t l g h))(new:derives G(row p e n u a v z))
 (E:derives G(swept p n t l u a))(bank:certificates G Q p):derives G(answers(fixed Q)p n t l u a).
Proof.
 apply ArithmeticFusedOccurrenceCopyRequests.introduce;intros J f i j m bi bj key0.
 pose proof(m _ old)as lrow;rewrite ArithmeticUniformStampObservers.row_ren in lrow.
 pose proof(m _ new)as rrow;rewrite ArithmeticUniformStampObservers.row_ren in rrow.
 pose(left:=fun k=>ArithmeticRankedCompactRows.field J(pars(ren f p))_ _ _ _ _ _ k(and_left _ _ _ lrow)).
 pose(right:=fun k=>ArithmeticRankedCompactRows.field J(pars(ren f p))_ _ _ _ _ _ k(and_left _ _ _ rrow)).
 pose(s:=fun k=>nth k[rn f n;rn f t;rn f l;Zero;rn f u;rn f a;Zero]Zero).
 eapply ArithmeticDevelopedQuerySafety.read;[exact(right 1)|exact(right 2)|exact(right 3)|exact(bank J f i j m bi bj)|].
 eapply(ArithmeticFusedOccurrenceCopyQuerySpan.pass J Q(ren f p)i j s).
 - intros k B;do 7(destruct k as [|k];[first[exact(left 1)|exact(left 2)|exact(left 3)|exact(right 2)|exact(right 3)|apply zero]|]);lia.
 - pose proof(m _ E)as edge;rewrite ArithmeticLiftedPassInvariant.graph_ren in edge;exact edge.
 - eapply ArithmeticDevelopedObservedNode.at_entry;exact(and_left _ _ _ rrow).
 - exact(ArithmeticFusedOccurrenceCopyShiftQuery.extract J Q(ren f p)_ _ _ i j(left 1)(left 2)(left 3)key0).
Qed.
Theorem registered G Q p q d v s r L C a h
 (S:ArithmeticUniformSweepSite.site G(observed(fixed Q))p q d(ArithmeticRankedRedexProgram.Application v)s(r 9))
 (E:derives G(ArithmeticUniformSweepProvenance.call_edges q v s r))(V:derives G(ArithmeticUniformSweepProvenance.call(observed(fixed Q))p d v s r))
 (F:ArithmeticUniformSweepBetaSource.frame G p v s d r L)(cp:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)C a h))
 (N:derives G(ArithmeticUniformSweepBeta.post p s r d a h)):
 derives G(swept p(s 1)(app s)(label s)(r 9)a).
Proof.
 pose(parent:=ArithmeticUniformSweepSite.parent S).
 pose(kids:=ArithmeticLiftedPassEdges.children G(core(fixed Q))p d(ArithmeticRankedRedexProgram.Application v)s _ _ _ _ _ _ V).
 pose(tables:=ArithmeticLiftedPassInvariant.graphs _ (core(fixed Q)) _ _ (ArithmeticUniformSweepSite.enabled S)).
 pose(edge:=ArithmeticLiftedPassBeta.install_beta G p q v s d r L C a h tables E F cp N parent(and_left _ _ _ kids)(and_right _ _ _ kids)).
 exact edge.
Qed.
Theorem at_firing G Q p q d v s r L C a h
 (S:ArithmeticUniformSweepSite.site G(observed(fixed Q))p q d(ArithmeticRankedRedexProgram.Application v)s(r 9))
 (E:derives G(ArithmeticUniformSweepProvenance.call_edges q v s r))(V:derives G(ArithmeticUniformSweepProvenance.call(observed(fixed Q))p d v s r))
 (F:ArithmeticUniformSweepBetaSource.frame G p v s d r L)(cp:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)C a h))
 (N:derives G(ArithmeticUniformSweepBeta.post p s r d a h))(bank:certificates G Q p):
 derives G(answers(fixed Q)p(s 1)(app s)(label s)(r 9)a).
Proof. eapply(across G Q p(s 1)(app s)(label s)(r 9)a _ _ _ _ _ _ (ArithmeticUniformSweepSite.parent S)(and_left _ _ _ N)(registered G Q p q d v s r L C a h S E V F cp N)bank). Qed.
End ArithmeticDevelopedRegisteredPrices.
Print Assumptions ArithmeticDevelopedRegisteredPrices.at_firing.
