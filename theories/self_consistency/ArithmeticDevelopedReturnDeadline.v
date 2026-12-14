(** The two outstanding price comparisons at a firing application. Ordinary
    sweeps, arbitrary binder shifts and the induction over the physical
    contractum all use the same bounded source query. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticRankedRedexProgram
 ArithmeticUniformSweepBetaSource ArithmeticUniformSweepProvenance ArithmeticUniformSweepSite ArithmeticUniformContractumSupply ArithmeticUniformSweepBeta
 ArithmeticFusedSelectedOrigins ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedOccurrenceCopyDeadline
 ArithmeticFusedOccurrenceCopyActiveDeadline ArithmeticFusedOccurrenceCopyBetaEdge ArithmeticFusedOccurrenceCopyReconstruction
 ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopySweepClosure ArithmeticFusedOccurrenceCopyResidual ArithmeticDevelopedReturnPrices.
Module ArithmeticDevelopedReturnDeadline.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation lex:=ArithmeticFusedSelectedOrigins.motive. Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive.
Local Abbreviation full Q:=(ArithmeticFusedOccurrenceCopyDeep.observed lex (fixed Q)). Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified.
Local Abbreviation work:=ArithmeticUniformSweepBetaSource.worker. Local Abbreviation post:=ArithmeticUniformSweepBeta.post. Local Abbreviation tables:=ArithmeticFusedOccurrenceCopyBetaEdge.tables.
Local Abbreviation app:=ArithmeticUniformSweepBetaSource.app. Local Abbreviation label:=ArithmeticUniformSweepBetaSource.label.
Definition prices Q P:=forall G p q d v s r L C a h,derives G(ArithmeticUniformSweepSite.allowed P p q)->
 ArithmeticUniformSweepSite.site G(full Q)p q d(ArithmeticRankedRedexProgram.Application v)s(r 9)->
 derives G(ArithmeticUniformSweepProvenance.call_edges q v s r)->derives G(ArithmeticUniformSweepProvenance.call(full Q)p d v s r)->
 frame G p v s d r L->derives G(cert(work p s r d)C a h)->derives G(post p s r d a h)->
 (ArithmeticFusedOccurrenceCopyResidual.needed G Q p(tables p s r d C)L s r *
 ArithmeticDevelopedReturnPrices.compares G(fixed Q)p d(s 1)(app s)(label s)(r 9)a(s 10))%type.
Theorem rules Q P (sites:prices Q P):ArithmeticUniformSweepProvenance.rules(clocked(fixed Q)P).
Proof.
 apply ArithmeticFusedOccurrenceCopyDeadline.assemble;[apply ArithmeticFusedOccurrenceCopySweepClosure.retained|].
 intros G p q d v s r L C a h permit S E V F cp N.
 destruct(sites G p q d v s r L C a h permit S E V F cp N)as [operators returned].
 pose(cpM:=and_left _ _ _ (ArithmeticFusedOccurrenceCopyBetaEdge.inner G p d v s r L C a h F cp)).
 eapply (ArithmeticFusedOccurrenceCopyActiveDeadline.at_return G(fixed Q)p q d v s r L C a h S V F cp N).
 - eapply(ArithmeticFusedOccurrenceCopyReconstruction.coverage G(fixed Q)lex p v s r L d C h a F V cp).
   exact(ArithmeticFusedOccurrenceCopyResidual.live G Q p(tables p s r d C)L s r v d F cpM operators).
 - eapply(ArithmeticDevelopedReturnPrices.returns G(fixed Q)p d(s 1)(app s)(label s)(r 9)a(s 10)h).
   + eapply ArithmeticUniformSweepBetaSource.observers;exact F.
   + exact(and_left _ _ _ N).
   + exact returned.
Qed.
End ArithmeticDevelopedReturnDeadline.
Print Assumptions ArithmeticDevelopedReturnDeadline.rules.
