(** Both sides of one triangle can come from independently chosen finite
    tables. The two incoming edges are restricted to a common local test. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticDomainDeductions ArithmeticDomainSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts
 ArithmeticCheckerProgram ArithmeticPositiveMonotonicity ArithmeticModelCarrier ArithmeticScopeCarrier ArithmeticScopePolynomialRecovery ArithmeticCallBounds
 ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticParallelPassBounds ArithmeticParallelPassData ArithmeticParallelPassExistence ArithmeticParallelPassModels
 ArithmeticParallelPassBudget ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses
 ArithmeticWorkerBodyParallelProgram ArithmeticSuperdevelopment ArithmeticTypedSourceSuperReplaySupply ArithmeticTypedSourceSuperReplayHeight ArithmeticTypedSourceGreedyReplay
 ArithmeticTypedSourceParallelContractum ArithmeticSuperdevelopmentTriangleSyntax ArithmeticSuperdevelopmentScopedTriangle ArithmeticSuperdevelopmentSquareAt
 ArithmeticSuperdevelopmentSubstitutionScope ArithmeticSuccessorDeductions ArithmeticSuperdevelopmentSubstitutionCases ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticTypedSourceLocalTriangle.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticParallelPassBounds.ArithmeticParallelPassBounds ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation fs:=(nat->term).
Local Abbreviation super:=ArithmeticSuperdevelopment.model.
Local Abbreviation pass:=ArithmeticWorkerBodyParallelProgram.pass.
Local Abbreviation share:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation ob:=ArithmeticParallelPassObservation.obs.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation law:=ArithmeticSuperdevelopmentSquareAt.law.
Local Abbreviation data_bound:=ArithmeticTypedSourceGreedyReplay.bound.
Local Abbreviation sc_limit:=ArithmeticSuperdevelopmentSubstitutionScope.limit.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation extends:=ArithmeticSourceModelWitnesses.extends.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition config w (p:fs) Q W A S Z B F (i:nat):=match i with
 |0=>runs w|1=>Q|2=>S|3=>Succ A|4=>W|5=>Z|14=>B|15=>F|16=>A|_=>share w p (i-6) end.
Definition scope_room G w A B (H:derives G (Le (sc_limit (runs w) A) B)):
 derives G (Le (ArithmeticScopePolynomialRecovery.capacity (ArithmeticScopeCarrier.scope_limit w)) B).
Proof.
 eapply transitive;[|exact H];unfold sc_limit,ArithmeticSuperdevelopmentSubstitutionScope.auxiliary.
 eapply transitive;[|apply ArithmeticScopeCarrier.carrier_bound,reflexive].
 eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
 pose (f:=fun t=>ArithmeticScopePolynomialRecovery.capacity (ArithmeticScopeCarrier.scope_limit t)).
 pose proof (ArithmeticParallelPassBudget.expression_monotone (f (Var 0)) G (fun _=>w) (fun _=>Succ (runs w))
 (fun _=>successor_right _ _ _ (transitive _ _ _ _ (source_region G w) (ArithmeticCallBounds.call_field G Context [region w;region w;region w] 0)))) as I.
 unfold f in I;rewrite !ArithmeticScopePolynomialRecovery.capacity_subst,!ArithmeticScopeCarrier.scope_limit_subst in I;exact I.
Defined.
Definition local G w p Q W A S Z B F (M:derives G (ready w p)) (MS:derives G (model A S (Succ A))) (MZ:derives G (super W S (Succ A) Z))
 (MB:derives G (model B F (Succ B))) (MQ:derives G (super (runs w) S (Succ A) Q)) (K:derives G (Le (raw w) A))
 (R:derives G (Le (it 383 w) W)) (L:derives G (Le (sc_limit (runs w) A) B))
 (square:derives G (law W Z S (Succ A) F (Succ B) (data_bound w))):
 ArithmeticSuperdevelopmentScopedTriangle.resources G (config w p Q W A S Z B F).
Proof.
 constructor;[reflexivity| |exact MS|exact MB|exact L|exact square].
 unfold ArithmeticSuperdevelopmentTriangleSyntax.setup;apply and_intro;[exact MQ|apply and_intro;[exact (ArithmeticTypedSourceParallelContractum.shared_model G w p M)|apply and_intro;[exact MZ|apply and_intro]]].
 - apply ArithmeticSuccessorDeductions.successor_monotone;exact K.
 - apply and_intro;[eapply ArithmeticModelCarrier.original_included;[exact K|get M|exact MS]|eapply transitive;[exact (ArithmeticTypedSourceGreedyReplay.triangle_price G w)|exact R]].
Defined.
Definition with_source_table G w A S X (use:forall K f Q,extends G K f->derives K (super (runs (rename_term f w)) (rename_term f S) (Succ (rename_term f A)) Q)->derives K (rename_formula f X)):derives G X.
Proof. eapply ex_elim;[exact (ArithmeticSuperdevelopment.exists_model G (runs w) S (Succ A))|].
 eapply (use _ Datatypes.S (Var 0));[apply ArithmeticSourceModelWitnesses.under_binder|rewrite <-runs_rename;eapply and_right;apply here]. Defined.
Definition with_tables G w A S X (use:forall K f p Q,extends G K f->derives K (ready (rename_term f w) p)->
 derives K (super (runs (rename_term f w)) (rename_term f S) (Succ (rename_term f A)) Q)->derives K (rename_formula f X)):derives G X.
Proof.
 apply (ArithmeticParallelPassModels.all_tables G w);intros K g p mv h mp.
 apply (with_source_table K (rename_term g w) (rename_term g A) (rename_term g S));intros J k Q m1 mq.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;eapply (use J (fun i=>k (g i)) (acted k p) Q).
 - intros U H;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact (m1 _ (mv _ H)).
 - rewrite <-ArithmeticEquality.rename_term_comp;pose proof (m1 _ mp) as h1;rewrite ready_rename in h1;exact h1.
 - rewrite (ArithmeticEquality.rename_term_comp w k g), (ArithmeticEquality.rename_term_comp S k g), (ArithmeticEquality.rename_term_comp A k g) in mq;exact mq.
Defined.
Definition from_tables G w p Q q V C R H W A S Z B F J T n t u v (MP:derives G (ready w p))
 (MQ:derives G (super (runs w) S (Succ A) Q)) (MR:derives G (model C R (Succ C))) (MH:derives G (super V R (Succ C) H))
 (MS:derives G (model A S (Succ A))) (MZ:derives G (super W S (Succ A) Z)) (MB:derives G (model B F (Succ B))) (MJ:derives G (model J T (Succ J)))
 (N:derives G (frame q)) (K:derives G (Le (raw w) A)) (U:derives G (Le (it 383 w) W)) (L:derives G (Le (sc_limit (runs w) A) B))
 (square:derives G (law W Z S (Succ A) F (Succ B) (data_bound w))) (X:derives G (Le (Add n t) w)) (SC:derives G (fact T (Succ J) Scope [n;t]))
 (E:derives G (pass V H n t u)) (O:derives G (ob q n t v)):derives G (pass W Z n u v).
Proof.
 pose (P:=config w p Q W A S Z B F).
 eapply (ArithmeticSuperdevelopmentScopedTriangle.triangle_edge G P n t u v).
 - exact (local G w p Q W A S Z B F MP MS MZ MB MQ K U L square).
 - eapply (ArithmeticScopePolynomialRecovery.from_fields G J T B F w n t);[exact MJ|exact MB|exact (scope_room _ _ _ _ L)|exact SC|
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact X]|eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact X]].
 - exact (ArithmeticTypedSourceSuperReplaySupply.restrict G V C R H (runs w) A S Q J T w n t u MR MH MS MQ (reflexive _ _) K MJ X SC E).
 - apply or_right;pose proof (ArithmeticTypedSourceGreedyReplay.observe G w p q n t v MP N O X (ArithmeticParallelPassExistence.scoped G J T w p n t MJ MP X SC)) as r.
   eapply and_left;eapply and_right;exact r.
Defined.
Theorem triangle G w q V C R H W A S Z B F J T n t u v
 (MR:derives G (model C R (Succ C))) (MH:derives G (super V R (Succ C) H))
 (MS:derives G (model A S (Succ A))) (MZ:derives G (super W S (Succ A) Z)) (MB:derives G (model B F (Succ B))) (MJ:derives G (model J T (Succ J)))
 (N:derives G (frame q)) (K:derives G (Le (raw w) A)) (U:derives G (Le (it 383 w) W)) (L:derives G (Le (sc_limit (runs w) A) B))
 (square:derives G (law W Z S (Succ A) F (Succ B) (data_bound w))) (X:derives G (Le (Add n t) w)) (SC:derives G (fact T (Succ J) Scope [n;t]))
 (E:derives G (pass V H n t u)) (O:derives G (ob q n t v)):derives G (pass W Z n u v).
Proof.
 apply (with_tables G w A S);intros I f p Q m mp mq;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename.
 pose proof (m _ MR) as mr;rewrite model_rename in mr.
 pose proof (m _ MH) as mh;rewrite ArithmeticSuperdevelopment.model_rename in mh.
 pose proof (m _ MS) as ms;rewrite model_rename in ms.
 pose proof (m _ MZ) as mz;rewrite ArithmeticSuperdevelopment.model_rename in mz.
 pose proof (m _ MB) as mb;rewrite model_rename in mb.
 pose proof (m _ MJ) as mj;rewrite model_rename in mj.
 pose proof (m _ N) as nn;rewrite ArithmeticParallelPassObservation.frame_rename in nn.
 pose proof (m _ K) as kk;cbn [rename_formula] in kk;rewrite raw_rename in kk.
 pose proof (m _ U) as uu;cbn [rename_formula] in uu;rewrite ArithmeticTermTowerBounds.iterate_rename in uu.
 pose proof (m _ L) as ll;cbn [rename_formula] in ll;rewrite ArithmeticSuperdevelopmentSubstitutionScope.limit_rename,runs_rename in ll.
 pose proof (m _ square) as sq;rewrite ArithmeticSuperdevelopmentSquareAt.law_rename in sq.
 unfold data_bound in sq;cbn [rename_term] in sq;rewrite runs_rename,forms_rename in sq.
 pose proof (m _ X) as xx;cbn [rename_formula rename_term] in xx.
 pose proof (m _ SC) as sc;rewrite fact_rename in sc;cbn [map rename_term] in sc.
 pose proof (m _ E) as ee;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename in ee.
 pose proof (m _ O) as oo;rewrite ArithmeticParallelPassObservation.obs_rename in oo.
 eapply from_tables;[exact mp|exact mq|exact mr|exact mh|exact ms|exact mz|exact mb|exact mj|exact nn|exact kk|exact uu|exact ll|exact sq|exact xx|exact sc|exact ee|exact oo].
Qed.
End ArithmeticTypedSourceLocalTriangle.
Print Assumptions ArithmeticTypedSourceLocalTriangle.triangle.
