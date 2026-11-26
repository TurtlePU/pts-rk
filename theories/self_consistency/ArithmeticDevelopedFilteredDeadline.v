(** Extra questions for normal or variable-headed operators require no
    new answer when a beta returns a lambda. At a firing the copy needs
    operator transport only for descendants of that actual body. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticRankedRedexProgram
 ArithmeticUniformSweepProvenance ArithmeticUniformSweepSite ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticUniformContractumSupply ArithmeticLiftedPassInvariant ArithmeticFusedSelectedOrigins
 ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopySweep ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedOccurrenceCopyDeadline ArithmeticFusedOccurrenceCopySweepClosure
 ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyRootedDeadline ArithmeticFusedOccurrenceCopyActiveDeadline ArithmeticFusedOccurrenceCopySpineDemand ArithmeticFusedOccurrenceCopySpineReturn
 ArithmeticDevelopedRegisteredPrices ArithmeticDevelopedRigidReturn ArithmeticDevelopedNormalDemand ArithmeticDevelopedNormalReturn ArithmeticDevelopedQueryInclusion.
Module ArithmeticDevelopedFilteredDeadline.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive. Local Abbreviation lex:=ArithmeticFusedSelectedOrigins.motive.
Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed. Local Abbreviation rules:=ArithmeticUniformSweepProvenance.rules.
Local Abbreviation full Q:=(ArithmeticFusedOccurrenceCopyDeep.observed lex(fixed Q)). Local Abbreviation core Q:=(ArithmeticFusedOccurrenceCopySweep.enrich(ArithmeticFusedOccurrenceCopyMotive.linked(ArithmeticFusedOccurrenceCopyDeep.nested lex(fixed Q))(fixed Q))).
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation work:=ArithmeticUniformSweepBetaSource.worker. Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified.
Local Abbreviation app:=ArithmeticUniformSweepBetaSource.app. Local Abbreviation label:=ArithmeticUniformSweepBetaSource.label. Local Abbreviation ans:=ArithmeticFusedOccurrenceCopyMotive.answers.
Definition grant Q:=ArithmeticFusedOccurrenceCopySpineDemand.motive(ArithmeticDevelopedNormalDemand.motive Q).
Lemma included Q:ArithmeticDevelopedQueryInclusion.included Q(grant Q).
Proof. intros G p n t l i j seed;apply or_left,or_left;exact seed. Qed.
Definition sites Q P:=forall G p q d v s r L C a h,derives G(ArithmeticUniformSweepSite.allowed P p q)->
 ArithmeticUniformSweepSite.site G(full(grant Q))p q d(ArithmeticRankedRedexProgram.Application v)s(r 9)->derives G(ArithmeticUniformSweepProvenance.call_edges q v s r)->
 derives G(ArithmeticUniformSweepProvenance.call(full(grant Q))p d v s r)->frame G p v s d r L->derives G(cert(work p s r d)C a h)->derives G(ArithmeticUniformSweepBeta.post p s r d a h)->
 (ArithmeticFusedOccurrenceCopyRootedDeadline.operators G(grant Q)p L s r d C a * derives G(ans(fixed Q)p(s 1)(app s)(label s)(r 9)a))%type.
Theorem assemble Q P(E0:sites Q P):rules(clocked(fixed(grant Q))P).
Proof.
 apply ArithmeticFusedOccurrenceCopyDeadline.assemble;[apply ArithmeticFusedOccurrenceCopySweepClosure.retained|].
 intros G p q d v s r L C a h allow S E V F cp N.
 destruct(E0 G p q d v s r L C a h allow S E V F cp N)as [ops prior].
 pose(edges:=ArithmeticDevelopedRegisteredPrices.registered G(grant Q)p q d v s r L C a h S E V F cp N).
 pose(graph:=ArithmeticLiftedPassInvariant.graphs _ (core(grant Q)) _ _ (ArithmeticUniformSweepSite.enabled S)).
 pose(row:=ArithmeticUniformSweepSite.parent S). pose(neg:=ArithmeticDevelopedRigidReturn.not_lambda G TApp (ArithmeticTreeCodes.pair_term(s 2)(s 3))(app s)ltac:(discriminate)(eq_reflexivity _ _)).
 eapply(ArithmeticFusedOccurrenceCopyActiveDeadline.from_tree G(fixed(grant Q))p q d v s r L C a h S V F cp N).
 - exact(ArithmeticFusedOccurrenceCopyRootedDeadline.at_firing G(grant Q)p q v s d r L C a h S E V F cp N ops).
 - eapply ArithmeticFusedOccurrenceCopySpineReturn.response;[exact graph|exact edges|exact(and_left _ _ _ row)|].
   eapply ArithmeticDevelopedNormalReturn.answers;[eapply and_left;exact(ArithmeticUniformSweepSite.supplied0 S)|exact graph|exact edges|exact row|exact neg|exact prior].
Qed.
End ArithmeticDevelopedFilteredDeadline.
Print Assumptions ArithmeticDevelopedFilteredDeadline.assemble.
