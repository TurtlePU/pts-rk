(** Source-query interface for hereditary reconstruction along a real
    ranked history. The worker, strict subtrees, argument offsets, two
    grades and fixed deadline are derived by the local EA deductions. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticRankedRedexProgram ArithmeticUniformSweepWitness ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance
 ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticUniformContractumSupply ArithmeticLiftedPassStorage ArithmeticUniformSweepInduction
 ArithmeticUniformStampObservers ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticNormalHistorySyntax ArithmeticFusedSelectedOrigins
 ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedOccurrenceCopyDeadline ArithmeticFusedOccurrenceCopyActiveDeadline ArithmeticFusedOccurrenceCopyActiveRoutes
 ArithmeticFusedOccurrenceCopyReconstruction ArithmeticFusedOccurrenceCopyBetaEdge ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopyTreeLive
 ArithmeticSourceModelWitnesses.
Module ArithmeticFusedOccurrenceCopyHereditary.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation lex:=ArithmeticFusedSelectedOrigins.motive. Local Abbreviation full Q:=(ArithmeticFusedOccurrenceCopyDeep.observed lex Q).
Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed. Local Abbreviation allowed:=ArithmeticUniformSweepSite.allowed.
Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation op:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation call:=ArithmeticUniformSweepProvenance.call. Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified. Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker.
Local Abbreviation post:=ArithmeticUniformSweepBeta.post. Local Abbreviation cb:=ArithmeticFusedOccurrenceCopyBetaEdge.tables.
Local Abbreviation keep:=ArithmeticFusedOccurrenceCopyDeadline.retained_rule. Local Abbreviation moved:=ArithmeticFusedOccurrenceCopyActiveRoutes.live.
Local Abbreviation edge:=ArithmeticFusedOccurrenceCopyBetaEdge.routes. Local Abbreviation app:=ArithmeticUniformSweepBetaSource.app. Local Abbreviation label:=ArithmeticUniformSweepBetaSource.label.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Record sources Q P:=Sources{
 structural:keep Q P;
 at_firing:forall G p q d v s r L C a h,derives G(allowed P p q)->site G(full Q)p q d(op v)s(r 9)->
 derives G(ArithmeticUniformSweepProvenance.call_edges q v s r)->derives G(call(full Q)p d v s r)->frame G p v s d r L->
 derives G(cert(worker p s r d)C a h)->derives G(post p s r d a h)->
 (moved G Q p(cb p s r d C)L s r * edge G Q p(cb p s r d C)s r(s 1)(app s)(label s))%type
}.
Theorem rules Q P (R:sources Q P):ArithmeticUniformSweepProvenance.rules(clocked Q P).
Proof.
 apply ArithmeticFusedOccurrenceCopyDeadline.assemble;[exact(structural Q P R)|].
 intros G p q d v s r L C a h allowed0 S E V F cp N;destruct(at_firing Q P R G p q d v s r L C a h allowed0 S E V F cp N) as [transfer rq].
 eapply (ArithmeticFusedOccurrenceCopyActiveDeadline.at_copy G Q p q d v s r L C a h S V F cp N);[|exact rq].
 exact (ArithmeticFusedOccurrenceCopyReconstruction.coverage G Q lex p v s r L d C h a F V cp transfer).
Qed.
Theorem fresh G Q P p q n t l h g u len H Z (R:sources Q P)
 (U:derives G(ArithmeticUniformSweepSite.supplied p q len))(L:derives G(allowed lex p q))(V:derives G(allowed P p q))(F:derives G(ArithmeticLiftedPassStorage.ready p q))
 (scope:derives G(ArithmeticUniformSweepInduction.scope p n t))(rank:derives G(ArithmeticUniformStampObservers.row p len n t l g h))
 (original:derives G(ArithmeticUniformSweepWitness.origin lex p n t l g h))(tree:derives G(ArithmeticFusedOccurrenceCopyTreeLive.good Q p n t l))
 (digits:derives G(ArithmeticNormalHistorySyntax.history(q 0)(q 5)n t u len H))
 (use:forall K f N,ext G K f->derives K(ArithmeticHereditaryNormalSetup.conditions N)->
 derives K(ArithmeticHereditaryNormalSyntax.normal N(rn f n)(rn f u))->derives K(rename_formula f Z)):derives G Z.
Proof. exact(ArithmeticFusedOccurrenceCopyDeadline.fresh_with G Q P p q n t l h g u len H Z(rules Q P R)U L V F scope rank original tree digits use). Qed.
End ArithmeticFusedOccurrenceCopyHereditary.
Print Assumptions ArithmeticFusedOccurrenceCopyHereditary.rules.
Print Assumptions ArithmeticFusedOccurrenceCopyHereditary.fresh.
