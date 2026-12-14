(** A physical history consumes source queries at its fixed allowed
    observer. The remaining beta reconstruction refers to its two strict
    output children only when its body was not the selected variable. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionNodeData
 ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformSweepWitness ArithmeticUniformSweepSite ArithmeticUniformSweepInduction ArithmeticUniformSweepProvenance ArithmeticUniformSweepStructural
 ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticUniformContractumSupply ArithmeticUniformHistoryStamp ArithmeticUniformHistoryNormal ArithmeticNormalHistorySyntax
 ArithmeticLiftedPassInvariant ArithmeticLiftedPassStorage ArithmeticLiftedPassEdges ArithmeticFusedSelectedOrigins ArithmeticFusedSelectedOriginRules ArithmeticFusedOccurrenceCopySweep
 ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyUniform ArithmeticFusedOccurrenceCopyRetain
 ArithmeticFusedOccurrenceCopyBetaEdge ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyOutput ArithmeticFusedOccurrenceCopyPolicy
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyDeadline.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram
 ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation lexical:=ArithmeticFusedSelectedOrigins.motive. Local Abbreviation full Q:=(ArithmeticFusedOccurrenceCopyDeep.observed lexical Q).
Local Abbreviation core Q:=(ArithmeticFusedOccurrenceCopyMotive.linked(ArithmeticFusedOccurrenceCopyDeep.nested lexical Q)Q).
Local Abbreviation base:=ArithmeticFusedOccurrenceCopyPolicy.base. Local Abbreviation observed:=ArithmeticFusedOccurrenceCopyPolicy.observed.
Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation released:=ArithmeticFusedOccurrenceCopyPolicy.open_site.
Local Abbreviation allowed:=ArithmeticUniformSweepSite.allowed. Local Abbreviation results:=ArithmeticUniformSweepSite.results.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified. Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker.
Local Abbreviation exp0:=ArithmeticUniformSweepBetaSource.app. Local Abbreviation label:=ArithmeticUniformSweepBetaSource.label.
Local Abbreviation call:=ArithmeticUniformSweepProvenance.call. Local Abbreviation post:=ArithmeticUniformSweepBeta.post. Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation table:=ArithmeticFusedOccurrenceCopyBetaEdge.tables. Local Abbreviation picked:=ArithmeticFusedOccurrenceCopyChoice.picked.
Local Abbreviation routes:=ArithmeticFusedOccurrenceCopyBetaEdge.routes. Local Abbreviation strict:=ArithmeticFusedOccurrenceCopyOutput.branches.
Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good. Local Abbreviation step:=ArithmeticUniformSweepWitness.transition.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Definition sources G Q p d (s r:fs) C a h:Type:=
 let cb:=table p s r d C in let J:=Not(picked cb Zero(r 3))::G in
 (routes G Q p cb s r(s 1)(exp0 s)(label s) *
 (routes J Q p cb s r(s 1)(r 9)a * strict J Q p d(s 1)(r 9)a(s 10)h))%type.
Definition retained_rule Q P:=forall G p q d b v s u x y l r h j,derives G(allowed P p q)->site G(full Q)p q d(shape b v)s u->
 derives G(results(full Q)p d(shape b v)s x y l r h j)->ArithmeticUniformSweepStructural.frame G p b v s d x y l r h j->
 ArithmeticFusedOccurrenceCopyRetain.routing G Q p b v s d x y l r h j.
Record reconstruction Q P:=Reconstruction {
 retained_queries:retained_rule Q P;
 copied_queries:forall G p q d v s r L C a h,derives G(allowed P p q)->site G(full Q)p q d(Application v)s(r 9)->
 derives G(ArithmeticUniformSweepProvenance.call_edges q v s r)->derives G(call(full Q)p d v s r)->frame G p v s d r L->
 derives G(cert(worker p s r d)C a h)->derives G(post p s r d a h)->sources G Q p d s r C a h
}.
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Definition under_frame G p v s d r L A (F:frame G p v s d r L):frame(A::G)p v s d r L.
Proof. destruct F;constructor;apply under;assumption. Defined.
Definition at_copy G Q p q d v s r L C a h (S:site G(full Q)p q d(Application v)s(r 9))
 (V:derives G(call(full Q)p d v s r))(F:frame G p v s d r L)
 (cp:derives G(cert(worker p s r d)C a h))(N:derives G(post p s r d a h))(O:sources G Q p d s r C a h):
 derives G(step(core Q)p(s 1)(exp0 s)(label s)(s 10)Zero(r 9)a h).
Proof.
 pose (lex:=ArithmeticFusedSelectedOriginRules.advance G p q d(Application v)s(r 9)(r 9)a h (ArithmeticFusedOccurrenceCopyUniform.bare _ _ _ _ _ _ _ _ S)(and_right _ _ _ (and_right _ _ _ N))).
 destruct O as [edge_queries [new_queries children]].
 pose (comp:=ArithmeticFusedOccurrenceCopyMotive.compare _ _ _ _ _ _ _ _ _ _ S V F).
 pose (M:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F);pose (cb:=table p s r d C).
 pose (copy:=ArithmeticFusedOccurrenceCopyBetaEdge.inner _ _ _ _ _ _ _ _ _ _ F cp).
 apply and_intro.
 - apply ArithmeticFusedOccurrenceCopyDeep.install;[eapply and_left;exact lex|].
   eapply or_elim;[apply classical with (A:=picked cb Zero(r 3))| |].
   + eapply (ArithmeticFusedOccurrenceCopyBetaEdge.selected_subtree _ lexical Q p cb d v s r a);[apply under;exact V|apply under;eapply and_left;exact copy|apply under;eapply and_right;exact copy|apply here].
   + pose (neg:=Not(picked cb Zero(r 3)));pose (J:=neg::G).
     eapply (ArithmeticFusedOccurrenceCopyOutput.build J Q p d(s 1)(r 9)a(s 10)h);[apply under;get M|apply under;eapply and_left;exact N| |exact children].
     eapply (ArithmeticFusedOccurrenceCopyBetaEdge.response J Q p cb v s r d L a h(r 9)a);
     [exact (under_frame _ _ _ _ _ _ _ neg F)|apply under;exact comp|apply under;eapply and_left;exact copy|apply under;eapply and_right;exact copy|apply under;exact N|
     apply under;exact (ArithmeticFusedOccurrenceCopyDeep.at_body _ lexical Q _ _ _ _ _ _ V F)|
     apply under;exact (ArithmeticFusedOccurrenceCopyDeep.at_argument _ lexical Q _ _ _ _ _ V)|exact new_queries].
 - apply ArithmeticFusedOccurrenceCopyMotive.insert_edge;[apply ArithmeticFusedOccurrenceCopyDeep.edge_in;eapply and_right;exact lex|].
   exact (ArithmeticFusedOccurrenceCopyBetaEdge.from_certificate G lexical Q p q d v s r L C a h(exp0 s)(label s) S V F cp N edge_queries).
Defined.
Definition beta_rule Q P:=forall G p q d v s r L C a h,derives G(allowed P p q)->site G(full Q)p q d(Application v)s(r 9)->
 derives G(ArithmeticUniformSweepProvenance.call_edges q v s r)->derives G(call(full Q)p d v s r)->frame G p v s d r L->
 derives G(cert(worker p s r d)C a h)->derives G(post p s r d a h)->
 derives G(step(core Q)p(s 1)(exp0 s)(label s)(s 10)Zero(r 9)a h).
Theorem assemble Q P (keep:retained_rule Q P)(contract:beta_rule Q P):ArithmeticUniformSweepProvenance.rules(observed Q P).
Proof.
 apply ArithmeticFusedOccurrenceCopySweep.rules;constructor.
 - intros G p q d v s u S;apply ArithmeticFusedOccurrenceCopyPolicy.close_edge;eapply ArithmeticFusedOccurrenceCopyUniform.leaf;exact (released _ _ _ _ _ _ _ _ _ S).
 - intros G p q d b v s u S;pose (C:=ArithmeticFusedOccurrenceCopyUniform.descend G Q p q d b v s u (released _ _ _ _ _ _ _ _ _ S)).
   apply and_intro;apply ArithmeticFusedOccurrenceCopyPolicy.close_origin;[eapply and_left|eapply and_right];exact C.
 - intros G p q d b v s u x y l r h j S D V F;pose (old:=released _ _ _ _ _ _ _ _ _ S);pose (kids:=ArithmeticFusedOccurrenceCopyPolicy.open_results _ _ _ _ _ _ _ _ _ _ _ _ _ V).
   apply ArithmeticFusedOccurrenceCopyPolicy.close_step;eapply ArithmeticFusedOccurrenceCopyUniform.retained;[exact old|exact kids|exact F|].
   eapply ArithmeticFusedOccurrenceCopyRetain.root;[exact old|exact F|eapply keep;[exact (ArithmeticFusedOccurrenceCopyPolicy.permission _ _ _ _ _ _ _ _ _ S)|exact old|exact kids|exact F]].
 - intros G p q d v s r L S D V F;eapply ArithmeticFusedOccurrenceCopyMotive.compare;[exact (released _ _ _ _ _ _ _ _ _ S)|eapply ArithmeticFusedOccurrenceCopyPolicy.open_results;exact V|exact F].
 - intros G p q d v s r L S D V F e K f C a h mv cp N.
   pose (chosen:=ArithmeticUniformSweepSite.lift _ _ _ _ _ _ _ _ _ _ mv S);pose (old:=released _ _ _ _ _ _ _ _ _ chosen).
   pose proof (mv _ V) as V0;rewrite ArithmeticLiftedPassEdges.call_ren in V0.
   pose (kids:=ArithmeticFusedOccurrenceCopyPolicy.open_results _ _ _ _ _ _ _ _ _ _ _ _ _ V0).
   pose proof (mv _ D) as E;rewrite ArithmeticLiftedPassEdges.call_edges_ren in E.
   pose (F0:=ArithmeticUniformSweepBeta.lift _ _ _ _ _ _ _ _ _ mv F).
   rewrite (ArithmeticLiftedPassEdges.cert_ext _ _ _ _ _ (ArithmeticUniformSweepBeta.worker_ren p s r d f)) in cp.
   apply ArithmeticFusedOccurrenceCopyPolicy.close_step;eapply (contract K (ren f p)(ren f q)(rn f d)v(ren f s)(ren f r) _ C a h);
   [exact (ArithmeticFusedOccurrenceCopyPolicy.permission _ _ _ _ _ _ _ _ _ chosen)|exact old|exact E|exact kids|exact F0|exact cp|exact N].
Qed.
Theorem rules Q P (R:reconstruction Q P):ArithmeticUniformSweepProvenance.rules(observed Q P).
Proof.
 apply assemble;[exact (retained_queries Q P R)|].
 intros G p q d v s r L C a h permit S E V F cp N;eapply (at_copy G Q p q d v s r L C a h S V F cp N).
 exact (copied_queries Q P R G p q d v s r L C a h permit S E V F cp N).
Qed.
Theorem fresh_with G Q P p q n t l h g u len H Z (algebra:ArithmeticUniformSweepProvenance.rules(observed Q P))
 (U:derives G(ArithmeticUniformSweepSite.supplied p q len))
 (L:derives G(allowed lexical p q))(V:derives G(allowed P p q))(F:derives G(ArithmeticLiftedPassStorage.ready p q))
 (scope:derives G(ArithmeticUniformSweepInduction.scope p n t))(rank:derives G(ArithmeticUniformStampObservers.row p len n t l g h))
 (original:derives G(ArithmeticUniformSweepWitness.origin lexical p n t l g h))(tree:derives G(good Q p n t l))
 (digits:derives G(ArithmeticNormalHistorySyntax.history(q 0)(q 5)n t u len H))
 (use:forall K f N,ext G K f->derives K(ArithmeticHereditaryNormalSetup.conditions N)->
 derives K(ArithmeticHereditaryNormalSyntax.normal N(rn f n)(rn f u))->derives K(rename_formula f Z)):derives G Z.
Proof.
 eapply (ArithmeticUniformHistoryNormal.fresh G (observed Q P)p q n t u len H g Z);[exact algebra|exact U|
 exact (ArithmeticFusedOccurrenceCopyPolicy.permit _ _ _ _ _ L V F)| |exact digits|exact use].
 eapply ArithmeticUniformHistoryStamp.pack;[exact scope|apply and_intro;[exact rank|]].
 apply ArithmeticLiftedPassInvariant.origin_in,ArithmeticFusedOccurrenceCopySweep.origin_in,ArithmeticFusedOccurrenceCopyDeep.install;
 [apply ArithmeticFusedOccurrenceCopyPolicy.origin_in;exact original|exact tree].
Qed.
Theorem fresh G Q P p q n t l h g u len H Z (R:reconstruction Q P)
 (U:derives G(ArithmeticUniformSweepSite.supplied p q len))
 (L:derives G(allowed lexical p q))(V:derives G(allowed P p q))(F:derives G(ArithmeticLiftedPassStorage.ready p q))
 (scope:derives G(ArithmeticUniformSweepInduction.scope p n t))(rank:derives G(ArithmeticUniformStampObservers.row p len n t l g h))
 (original:derives G(ArithmeticUniformSweepWitness.origin lexical p n t l g h))(tree:derives G(good Q p n t l))
 (digits:derives G(ArithmeticNormalHistorySyntax.history(q 0)(q 5)n t u len H))
 (use:forall K f N,ext G K f->derives K(ArithmeticHereditaryNormalSetup.conditions N)->
 derives K(ArithmeticHereditaryNormalSyntax.normal N(rn f n)(rn f u))->derives K(rename_formula f Z)):derives G Z.
Proof. exact (fresh_with G Q P p q n t l h g u len H Z (rules Q P R) U L V F scope rank original tree digits use). Qed.
End ArithmeticFusedOccurrenceCopyDeadline.
Print Assumptions ArithmeticFusedOccurrenceCopyDeadline.rules.
Print Assumptions ArithmeticFusedOccurrenceCopyDeadline.fresh.
