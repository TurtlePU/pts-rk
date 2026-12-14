(** One greedy sweep preserves any scoped superdevelopment edge, including its exact endpoints in finite question tables. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticDomainDeductions ArithmeticDomainSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts
 ArithmeticCheckerProgram ArithmeticPositiveMonotonicity ArithmeticModelCarrier ArithmeticScopeCarrier ArithmeticScopePolynomialRecovery ArithmeticCallBounds
 ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticParallelPassBounds ArithmeticParallelPassData ArithmeticParallelPassExistence ArithmeticParallelPassModels
 ArithmeticParallelPassBudget ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses
 ArithmeticWorkerBodyParallelProgram ArithmeticSuperdevelopment ArithmeticTypedSourceSuperReplaySupply ArithmeticTypedSourceSuperReplayHeight ArithmeticTypedSourceGreedyReplay
 ArithmeticTypedSourceParallelContractum ArithmeticSuperdevelopmentTriangleSyntax ArithmeticSuperdevelopmentScopedTriangle ArithmeticSuperdevelopmentSquareAt
 ArithmeticTypedSourceSuperReplayData ArithmeticTypedSourceLocalTriangle ArithmeticSuperdevelopmentSubstitutionScope ArithmeticSuccessorDeductions ArithmeticSuperdevelopmentSubstitutionCases ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticTypedSourceSuperMonotonicity.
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
Definition with_image G w V C R H J T n t u X (MR:derives G (model C R (Succ C))) (MH:derives G (super V R (Succ C) H))
 (MJ:derives G (model J T (Succ J))) (K:derives G (Le (Add n t) w)) (SC:derives G (fact T (Succ J) Scope [n;t])) (E:derives G (pass V H n t u))
 (use:forall I f B F,extends G I f->derives I (model B F (Succ B))->derives I (fact F (Succ B) Scope [rename_term f n;rename_term f u])->derives I (rename_formula f X)):derives G X.
Proof.
 apply (ArithmeticTypedSourceSuperReplaySupply.fresh G w);intros I f p Q mv L.
 pose proof (mv _ MR) as mr;rewrite model_rename in mr.
 pose proof (mv _ MH) as mh;rewrite ArithmeticSuperdevelopment.model_rename in mh.
 pose proof (mv _ MJ) as mj;rewrite model_rename in mj.
 pose proof (mv _ SC) as sc;rewrite fact_rename in sc;cbn [map rename_term] in sc.
 pose proof (mv _ E) as e;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename in e.
 pose proof (mv _ K) as x;cbn [rename_formula rename_term] in x.
 pose proof (ArithmeticTypedSourceSuperReplaySupply.receive I _ _ _ _ _ p Q _ _ _ _ _ mr mh L mj x sc e) as out.
 pose proof (and_left _ _ _ L) as rd.
 eapply (use I f (scopes (rename_term f w)) (p 2));[exact mv|get rd|get out].
Defined.
Theorem monotone G w box q s V C R H W A S Z B F J T n t u v y
 (MR:derives G (model C R (Succ C))) (MH:derives G (super V R (Succ C) H)) (MS:derives G (model A S (Succ A))) (MZ:derives G (super W S (Succ A) Z))
 (MB:derives G (model B F (Succ B))) (MJ:derives G (model J T (Succ J))) (N:derives G (frame q)) (P:derives G (frame s))
 (X:derives G (Le (Add n t) w)) (D:derives G (Le (it 26 w) box)) (K:derives G (Le (raw box) A)) (U:derives G (Le (it 383 box) W))
 (L:derives G (Le (sc_limit (runs box) A) B)) (square:derives G (law W Z S (Succ A) F (Succ B) (data_bound box)))
 (SC:derives G (fact T (Succ J) Scope [n;t])) (E:derives G (pass V H n t u)) (O:derives G (ob q n t v)) (O2:derives G (ob s n u y)):
 derives G (pass W Z n v y).
Proof.
 pose proof (transitive _ _ _ _ X (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 26 G w) D)) as xt.
 pose proof (transitive _ _ _ _ (ArithmeticTypedSourceSuperReplaySupply.size G V C R H J T w n t u MR MH MJ X SC E) D) as xu.
 pose proof (ArithmeticTypedSourceLocalTriangle.triangle G box q V C R H W A S Z B F J T n t u v MR MH MS MZ MB MJ N K U L square xt SC E O) as edge.
 eapply (with_image G w V C R H J T n t u);[exact MR|exact MH|exact MJ|exact X|exact SC|exact E|];intros I f B' F' mv md sc.
 rewrite ArithmeticWorkerBodyParallelProgram.pass_rename.
 pose proof (mv _ MS) as ms;rewrite model_rename in ms.
 pose proof (mv _ MZ) as mz;rewrite ArithmeticSuperdevelopment.model_rename in mz.
 pose proof (mv _ MB) as mb;rewrite model_rename in mb.
 pose proof (mv _ P) as ss;rewrite ArithmeticParallelPassObservation.frame_rename in ss.
 pose proof (mv _ K) as kk;cbn [rename_formula] in kk;rewrite raw_rename in kk.
 pose proof (mv _ U) as uu;cbn [rename_formula] in uu;rewrite ArithmeticTermTowerBounds.iterate_rename in uu.
 pose proof (mv _ L) as ll;cbn [rename_formula] in ll;rewrite ArithmeticSuperdevelopmentSubstitutionScope.limit_rename,runs_rename in ll.
 pose proof (mv _ square) as sq;rewrite ArithmeticSuperdevelopmentSquareAt.law_rename in sq.
 unfold data_bound in sq;cbn [rename_term] in sq;rewrite runs_rename,forms_rename in sq.
 pose proof (mv _ xu) as xx;cbn [rename_formula rename_term] in xx.
 pose proof (mv _ edge) as ee;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename in ee.
 pose proof (mv _ O2) as oo;rewrite ArithmeticParallelPassObservation.obs_rename in oo.
 eapply ArithmeticTypedSourceLocalTriangle.triangle;[exact ms|exact mz|exact ms|exact mz|exact mb|exact md|exact ss|exact kk|exact uu|exact ll|exact sq|exact xx|exact sc|exact ee|exact oo].
Qed.
End ArithmeticTypedSourceSuperMonotonicity.
Print Assumptions ArithmeticTypedSourceSuperMonotonicity.monotone.
