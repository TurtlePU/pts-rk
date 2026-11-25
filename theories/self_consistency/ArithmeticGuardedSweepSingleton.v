(** For a normal argument and body, choose the original singleton rows in a
    common observer which can read the supplied worker. This construction
    uses their depths and normal syntax and is independent of their grades. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticHereditaryFacts ArithmeticHereditaryProgram ArithmeticHereditaryConstructors ArithmeticTypedDestinationCarriers ArithmeticTypedSourceTransfer ArithmeticNormalizedProgram
 ArithmeticVariableListBounds ArithmeticElementaryIdentityExport ArithmeticGuardedArgumentCarriers ArithmeticScopeCarrier ArithmeticSubstitutionModelRecovery
 ArithmeticFusedZeroSelection ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameProvider ArithmeticSourceModelWitnesses ArithmeticDomainSyntax
 ArithmeticFusedZeroModelChoice ArithmeticTypedModelSyntax ArithmeticFusedOuterPassSingleFrame ArithmeticFormulaActions.
Module ArithmeticGuardedSweepSingleton.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation work:=ArithmeticFusedOuterPassSingleFrame.work. Local Abbreviation seed:=ArithmeticFusedOuterPassSingleFrame.seed.
Local Abbreviation ext:=(binary GExtend). Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum. Local Abbreviation size:=ArithmeticSubstitutionModelRecovery.size.
Local Abbreviation sc:=ArithmeticScopeCarrier.scope_limit. Local Abbreviation qry:=ArithmeticHereditaryProgram.query. Local Abbreviation cap:=ArithmeticVariableListBounds.limit.
Local Abbreviation model:=ArithmeticTypedModelSyntax.instance. Local Abbreviation idop:=ArithmeticHereditaryProgram.Identity.
Local Abbreviation scopeop:=ArithmeticHereditaryProgram.EnvScope. Local Abbreviation pushop:=ArithmeticHereditaryProgram.Push.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in field r].
Definition cost K D n I U:=sum [syntax_bound K;normal_bound K;worker_bound K;syntax_bound D;worker_bound D;size (normal_bound K);sc (normal_bound K);
 qry pushop [Zero;n;U;ext I U];qry scopeop [n;Succ n;ext I U]].
Lemma cost_ren K D n I U f:rn f (cost K D n I U)=cost (rename_parameters f K)(rename_parameters f D)(rn f n)(rn f I)(rn f U).
Proof. unfold cost,sum,qry;cbn [fold_right rename_term];rewrite ArithmeticSubstitutionModelRecovery.size_rename,ArithmeticScopeCarrier.scope_limit_rename,
 !ArithmeticCallSyntax.invoke_rename;cbn [map rename_term];rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition complete G K D n t U I L (mk:derives G (conditions K))(md:derives G (conditions D))(ml:derives G (conditions L))
 (tb:derives G (nf K (Succ n)t))(nu:derives G (nf K n U))(id:derives G (work D idop [n;I]))(scoped:derives G (work D scopeop [n;n;I]))
 (sy:derives G (Le (cost K D n I U)(syntax_bound L)))(no:derives G (Le (cost K D n I U)(normal_bound L)))
 (wk:derives G (Le (cost K D n I U)(worker_bound L))):derives G (seed L n I U t).
Proof.
 Local Ltac pay h:=eapply transitive;[|exact h];unfold cost;ArithmeticFusedZeroSelection.pick.
 pose proof (ArithmeticGuardedArgumentCarriers.data_from_source G K L n t U mk ml ltac:(pay sy) ltac:(pay sy) ltac:(pay sy) tb nu) as data.
 pose proof (ArithmeticTypedDestinationCarriers.worker G D L idop [n;I] md ml ltac:(pay sy) ltac:(pay wk) id) as live.
 pose proof (ArithmeticTypedDestinationCarriers.worker G D L scopeop [n;n;I] md ml ltac:(pay sy) ltac:(pay wk) scoped) as env0.
 assert (inc:derives G (ArithmeticTypedSourceTransfer.includes K L)).
 { apply and_intro;[exact (ArithmeticTypedSourceTransfer.joint _ _ mk)|apply and_intro;[exact (ArithmeticTypedSourceTransfer.joint _ _ ml)|apply and_intro;[pay sy|pay no]]]. }
 unfold seed;apply and_intro;[exact ml|apply and_intro;[exact live|apply and_intro]].
 - eapply ArithmeticHereditaryConstructors.push_zero;[exact (worker_model _ _ ml)|exact live|pay wk].
 - apply and_intro;[eapply ArithmeticHereditaryConstructors.scope_extension;[exact (worker_model _ _ ml)|exact env0|field data|pay wk]|apply and_intro;[field data|]].
   exact (ArithmeticTypedSourceTransfer.auxiliary G K L ArithmeticNormalizedProgram.Normal [n;U] inc nu).
Defined.
Definition provider G K n t U goal:=forall J f,mv G J f->forall L I,derives J (seed L (rn f n) I (rn f U)(rn f t))->
 derives J (Le (rn f (syntax_bound K))(syntax_bound L))->derives J (Le (rn f (worker_bound K))(worker_bound L))->derives J (rename_formula f goal).
Definition extend G K D n t U I goal (mk:derives G (conditions K))(md:derives G (conditions D))(tb:derives G (nf K (Succ n)t))(nu:derives G (nf K n U))
 (id:derives G (work D idop [n;I]))(scoped:derives G (work D scopeop [n;n;I]))(use:provider G K n t U goal):derives G goal.
Proof.
 eapply (ArithmeticFusedZeroModelChoice.typed G (cost K D n I U));intros J f m R V T A chosen bounds;rewrite cost_ren in chosen.
 pose (K1:=rename_parameters f K);pose (D1:=rename_parameters f D);pose (w:=cost K1 D1 (rn f n)(rn f I)(rn f U));pose (L:=model w R V T A).
 pose proof (m _ mk) as mk1;rewrite conditions_rename in mk1. pose proof (m _ md) as md1;rewrite conditions_rename in md1.
 pose proof (m _ tb) as tb1;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in tb1. pose proof (m _ nu) as nu1;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nu1.
 pose proof (m _ id) as id1;unfold work in id1;rewrite ArithmeticHereditaryFacts.fact_rename in id1. pose proof (m _ scoped) as e1;unfold work in e1;rewrite ArithmeticHereditaryFacts.fact_rename in e1.
 apply (use J f m L (rn f I)).
 - eapply (complete J K1 D1 (rn f n)(rn f t)(rn f U)(rn f I)L);[exact mk1|exact md1|exact (ArithmeticTypedModelSyntax.ready _ _ _ _ _ _ chosen)|exact tb1|exact nu1|exact id1|exact e1|
   apply ArithmeticTypedModelSyntax.syntax_cover|apply ArithmeticTypedModelSyntax.normal_cover|apply reflexive].
 - eapply transitive;[|apply ArithmeticTypedModelSyntax.syntax_cover];unfold w,cost;ArithmeticFusedZeroSelection.pick.
 - unfold w,cost;ArithmeticFusedZeroSelection.pick.
Defined.
Definition choose G K n t U goal (mk:derives G (conditions K))(tb:derives G (nf K (Succ n)t))(nu:derives G (nf K n U))
 (use:provider G K n t U goal):derives G goal.
Proof.
 eapply (ArithmeticFusedZeroModelChoice.typed G (cap n));intros J f m R V T A chosen bounds;rewrite ArithmeticVariableListBounds.limit_rename in chosen.
 pose (w:=cap (rn f n));pose (D:=model w R V T A);pose (md:=ArithmeticTypedModelSyntax.ready _ _ _ _ _ _ chosen).
 pose (cert:=ArithmeticElementaryIdentityExport.identity_at J (rn f n)(syntax_bound D) w R T (rn f n) (original_model _ _ md)(worker_model _ _ md)
  (ArithmeticTypedModelSyntax.syntax_cover _ _) (reflexive _ _) (reflexive _ _)).
 pose proof (m _ mk) as mk1;rewrite conditions_rename in mk1. pose proof (m _ tb) as tb1;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in tb1.
 pose proof (m _ nu) as nu1;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nu1.
 eapply ex_elim;[exact cert|]. unfold shift_formula. match goal with |-derives (?F::?J0) _=>pose (m1:=ArithmeticSourceModelWitnesses.under_binder J F) end.
 pose proof (m1 _ md) as md2;rewrite conditions_rename in md2. pose proof (m1 _ mk1) as mk2;rewrite conditions_rename in mk2.
 pose proof (m1 _ tb1) as tb2;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in tb2. pose proof (m1 _ nu1) as nu2;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nu2.
 eapply (extend _ (rename_parameters S (rename_parameters f K))(rename_parameters S D)(shift_term (rn f n))(shift_term (rn f t))(shift_term (rn f U))(Var 0));
 [exact mk2|exact md2|exact tb2|exact nu2|eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here|].
 intros C g more L I seed0 syn work0;rewrite !ArithmeticDomainSyntax.rename_formula_comp.
 pose (mv0:=ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ m m1) more).
 apply (use C (fun i=>g (S (f i))) mv0 L I).
 - unfold shift_term in seed0;rewrite !ArithmeticEquality.rename_term_comp in seed0;exact seed0.
 - change (derives C (Le (rn g (rn S (rn f (syntax_bound K))))(syntax_bound L))) in syn;rewrite !ArithmeticEquality.rename_term_comp in syn;exact syn.
 - change (derives C (Le (rn g (rn S (rn f (worker_bound K))))(worker_bound L))) in work0;rewrite !ArithmeticEquality.rename_term_comp in work0;exact work0.
Defined.
End ArithmeticGuardedSweepSingleton.
Print Assumptions ArithmeticGuardedSweepSingleton.choose.
