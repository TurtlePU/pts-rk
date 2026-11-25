(** A successful rank-one hereditary application to a literal lambda gives
    precisely the raw beta contraction prescribed by one greedy sweep. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticNormalViews ArithmeticBinaryConstructors
 ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticFusedReturnedApplication ArithmeticFusedZeroSelection
 ArithmeticFusedZeroModelChoice ArithmeticTypedModelSyntax ArithmeticWorkerBodyZeroOutputs ArithmeticSubstitutionModelRecovery
 ArithmeticGuardedArgumentCarriers ArithmeticScopeCarrier ArithmeticHereditaryCarrier ArithmeticModelCarrier ArithmeticSubstitutionFunctionality.
Module ArithmeticFusedOuterPassBeta.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation lam:=(binary TLam).
Local Abbreviation NF:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation work K op xs:=(ArithmeticHereditaryFacts.fact (worker_table K) (Succ (worker_bound K)) op xs).
Local Abbreviation one:=(Succ Zero).
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation inst0:=ArithmeticTypedModelSyntax.instance.
Local Abbreviation contracted:=ArithmeticParallelPassViewSyntax.contracted.
Local Abbreviation size:=ArithmeticSubstitutionModelRecovery.size. Local Abbreviation sc:=ArithmeticScopeCarrier.scope_limit.
Definition budget K (p:nat->term):=sum [syntax_bound K;worker_bound K;size (normal_bound K);sc (normal_bound K);p 2].
Lemma budget_ren K p f:rn f (budget K p)=budget (rename_parameters f K) (ArithmeticParallelPassObservation.ren f p).
Proof. unfold budget,sum;cbn [fold_right rename_term];rewrite ArithmeticSubstitutionModelRecovery.size_rename,ArithmeticScopeCarrier.scope_limit_rename;reflexivity. Qed.
Definition at_table G K p n a b U v z R N T A (mk:derives G (conditions K)) (mf:derives G (frame p))
 (nf:derives G (NF K n (lam a b))) (nu:derives G (NF K n U))
 (row:derives G (work K ArithmeticHereditaryProgram.Apply [one;n;lam a b;U;v])) (given:derives G (contracted p b U z))
 (chosen:derives G (ArithmeticTypedModelSyntax.point (budget K p) R N T A)):derives G (Eq v z).
Proof.
 pose (w:=budget K p). pose (L:=inst0 w R N T A). pose (ml:=ArithmeticTypedModelSyntax.ready _ _ _ _ _ _ chosen).
 pose (sub:=ArithmeticFusedReturnedApplication.application G K Zero n a b U v mk row).
 pose (children:=ArithmeticNormalViews.node_children G ArithmeticBinaryConstructors.LamNode _ _ _ _ _ n a b (normal_model _ _ mk) nf).
 assert (sk:derives G (Le (syntax_bound K) (syntax_bound L))) by (eapply transitive;[|apply ArithmeticTypedModelSyntax.syntax_cover];unfold w,budget;ArithmeticFusedZeroSelection.pick).
 assert (data:derives G (ArithmeticWorkerBodyZeroOutputs.data (syntax_bound L) R (normal_bound K) n b U)).
 { eapply ArithmeticGuardedArgumentCarriers.data_from_source;[exact mk|exact ml|exact sk| | |exact (and_right _ _ _ children)|exact nu].
   all:eapply transitive;[|apply ArithmeticTypedModelSyntax.syntax_cover];unfold w,budget;ArithmeticFusedZeroSelection.pick. }
 assert (actual:derives G (work L ArithmeticHereditaryProgram.SubstituteForm [Zero;Zero;n;b;U;v])).
 { eapply ArithmeticHereditaryCarrier.two_model_fact;[|exact sk|exact (original_model _ _ mk)|exact (original_model _ _ ml)|
 exact (worker_model _ _ mk)|exact (worker_model _ _ ml)|exact sub]. unfold w,budget;ArithmeticFusedZeroSelection.pick. }
 eapply (ArithmeticSubstitutionFunctionality.substitution_unique G (syntax_bound L) R Zero U b);[exact (original_model _ _ ml)| |].
 - eapply ArithmeticWorkerBodyZeroOutputs.original_fact;[apply and_intro;[exact (original_model _ _ ml)|exact (worker_model _ _ ml)]|exact data|exact actual].
 - eapply (ArithmeticModelCarrier.original_fact G (p 2) (syntax_bound L));[|exact (and_left _ _ _ mf)|exact (original_model _ _ ml)|exact given].
   eapply transitive;[|apply ArithmeticTypedModelSyntax.syntax_cover];unfold w,budget;ArithmeticFusedZeroSelection.pick.
Defined.
Definition agree G K p n a b U v z (mk:derives G (conditions K)) (mf:derives G (frame p))
 (nf:derives G (NF K n (lam a b))) (nu:derives G (NF K n U))
 (row:derives G (work K ArithmeticHereditaryProgram.Apply [one;n;lam a b;U;v])) (given:derives G (contracted p b U z)):derives G (Eq v z).
Proof.
 eapply (ArithmeticFusedZeroModelChoice.typed G (budget K p));intros J f move R N T A m bounds.
 rewrite budget_ren in m. pose proof (move _ mk) as km;rewrite conditions_rename in km.
 pose proof (move _ mf) as fm;rewrite ArithmeticParallelPassObservation.frame_rename in fm.
 pose proof (move _ nf) as fn;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in fn.
 pose proof (move _ nu) as un;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in un.
 pose proof (move _ row) as rr;rewrite ArithmeticHereditaryFacts.fact_rename in rr;cbn [map rename_term] in rr;rewrite ArithmeticBinaryConstructors.binary_rename in rr.
 pose proof (move _ given) as gg;rewrite ArithmeticParallelPassViewSyntax.contracted_rename in gg.
 eapply at_table;[exact km|exact fm|exact fn|exact un|exact rr|exact gg|exact m].
Defined.
End ArithmeticFusedOuterPassBeta.
Print Assumptions ArithmeticFusedOuterPassBeta.agree.
