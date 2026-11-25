(** A raw sort has its literal value. A raw variable and the hereditary
    variable read the same entry. In a normal environment each such value
    is fixed by a greedy pass in any observing model. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormal ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryInversion
 ArithmeticHereditaryFunctionLeaves ArithmeticFusedBinderAssembly ArithmeticTypedEnvironmentSyntax ArithmeticRawReplacementProgram
 ArithmeticRawReplacementFunctionLeaves ArithmeticSharedEnvironmentCarrier ArithmeticWorkerBodyZeroSyntax ArithmeticFactTransport
 ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticFusedZeroFrameWitnesses ArithmeticParallelPassFunctionality ArithmeticWorkerBodyParallelProgram ArithmeticTypedSourceParallelContractum
 ArithmeticParallelPassObservation ArithmeticParallelPassNodeAgreement.
Module ArithmeticFusedOuterPassLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.
Local Abbreviation one:=(Succ Zero). Local Abbreviation rn:=rename_term.
Local Abbreviation wr:=ArithmeticTypedEnvironmentSyntax.replaced. Local Abbreviation en:=ArithmeticHereditaryNormalSyntax.environment.
Local Abbreviation rr:=ArithmeticWorkerBodyZeroSyntax.raw. Local Abbreviation obs:=ArithmeticParallelPassObservation.obs.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Definition raw_model K T:=ArithmeticRawReplacementProgram.model (worker_bound K) (syntax_table K) (Succ (syntax_bound K)) T (Succ (worker_bound K)).
Lemma raw_model_ren K T f:rename_formula f (raw_model K T)=raw_model (rename_parameters f K) (rn f T).
Proof. apply ArithmeticRawReplacementProgram.model_rename. Qed.
Definition fix_normal G K p n v z (mk:derives G (conditions K)) (mp:derives G (frame p))
 (normal:derives G (ArithmeticHereditaryNormalSyntax.normal K n v)) (o:derives G (obs p n v z)):derives G (Eq v z).
Proof.
 pose proof (renaming _ _ S mk) as mm;rewrite conditions_rename in mm.
 pose proof (renaming _ _ S mp) as fp;rewrite ArithmeticParallelPassObservation.frame_rename in fp.
 pose proof (renaming _ _ S normal) as nn;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nn.
 pose proof (renaming _ _ S o) as oo;rewrite ArithmeticParallelPassObservation.obs_rename in oo.
 eapply ex_elim;[exact (ArithmeticWorkerBodyParallelProgram.exists_model G Zero (syntax_table K) (Succ (syntax_bound K))
   (normal_table K) (Succ (normal_bound K)))|]. unfold shift_formula;cbn [rename_formula].
 eapply (ArithmeticParallelPassFunctionality.observed _ (ArithmeticTypedSourceParallelContractum.source (rename_parameters S K) (Var 0))
   (ArithmeticParallelPassObservation.ren S p) (shift_term n) (shift_term v)).
 - apply and_intro;[apply under;exact (original_model _ _ mm)|apply and_intro;[apply under;exact (normal_model _ _ mm)|eapply and_right;apply here]].
 - apply under;exact fp.
 - apply or_left,and_intro;[apply or_left,under;exact nn|apply eq_reflexivity].
 - apply under;exact oo.
Defined.
Definition pinned G K p n E t x v z (mk:derives G (conditions K)) (mp:derives G (frame p))
 (env0:derives G (en K n E)) (w:derives G (wr K one n E t v)) (o:derives G (obs p n x z))
 (equal:derives G (Eq x v)):derives G (Eq v z).
Proof. eapply (fix_normal G K p n);[exact mk|exact mp|exact (ArithmeticHereditaryNormal.replace_normal _ _ _ _ _ _ _ mk w env0)|
 exact (ArithmeticParallelPassNodeAgreement.input _ _ _ _ _ _ equal o)]. Defined.
Definition sort G K T p n E a x v z (mk:derives G (conditions K)) (mr:derives G (raw_model K T)) (mp:derives G (frame p))
 (env0:derives G (en K n E)) (r:derives G (rr (worker_bound K) T n E (unary TSort a) x))
 (w:derives G (wr K one n E (unary TSort a) v)) (o:derives G (obs p n x z)):derives G (Eq v z).
Proof.
 eapply pinned;[exact mk|exact mp|exact env0|exact w|exact o|].
 eapply transitivity;[apply symmetry;exact (ArithmeticRawReplacementFunctionLeaves.sort_value _ _ _ _ _ _ _ _ _ mr r)|
 exact (ArithmeticHereditaryFunctionLeaves.sort_value _ (ArithmeticFusedBinderAssembly.worker K) _ _ _ _ _ (ArithmeticFusedBinderAssembly.functional _ _ mk) w)].
Defined.
Definition variable_equal G K T n E a x v (mk:derives G (conditions K)) (mr:derives G (raw_model K T))
 (r:derives G (rr (worker_bound K) T n E (unary TVar a) x)) (w:derives G (wr K one n E (unary TVar a) v)):derives G (Eq x v).
Proof.
 pose (B:=worker_bound K). pose (R:=syntax_table K). pose (d:=Succ (syntax_bound K)). pose (H:=worker_table K).
 eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticHereditaryInversion.replace_invert G TVar B R d H (Succ B) one n E a v (worker_model _ _ mk) w)].
 split;[|exact tt]. unfold ArithmeticRelativeHornCases.branch,raise;cbn [rename_formula].
 match goal with |-derives (?F::?J) _=>pose (m:=ArithmeticFusedZeroFrameWitnesses.raised 6 B G F);
 let C:=constr:(F::J) in let rule:=constr:(ArithmeticHereditaryProgram.replace_variable) in
 let target:=constr:([one;n;E;unary TVar a;v]) in let local:=constr:([Var 0;Var 1;Var 2;unary TVar (Var 3);Var 5]) in
 let op:=constr:(ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace) in
 pose proof (ArithmeticRelativeHornArguments.argument C rule R d H (Succ B) op local target 2 eq_refl (here J F)) as ee;
 pose proof (ArithmeticRelativeHornArguments.argument C rule R d H (Succ B) op local target 3 eq_refl (here J F)) as ea;
 pose proof (ArithmeticRelativeHornArguments.argument C rule R d H (Succ B) op local target 4 eq_refl (here J F)) as ev;
 pose proof (ArithmeticRelativeHornArguments.recursive_premise C rule R d H (Succ B)
 (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace target) 0
 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvGet) [Var 2;Var 4;Var 5] ltac:(cbn;lia) eq_refl (here J F)) as get0;
 pose proof (ArithmeticRelativeHornArguments.external_premise C rule R d H (Succ B)
 (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace target) 0 Natural [Var 3;Var 4] ltac:(cbn;lia) eq_refl (here J F)) as nat0 end.
 cbn [nth] in ee,ea,ev;unfold up in ea;rewrite ArithmeticArgumentPruning.unary_rename in ea.
 pose (ae:=ArithmeticTreeDeductions.unary_injective _ TVar _ _ ea).
 pose proof (m _ mk) as mk1;rewrite conditions_rename in mk1. pose proof (m _ mr) as mr1;rewrite raw_model_ren in mr1.
 pose proof (m _ r) as r1;unfold rr in r1;rewrite ArithmeticRawReplacementProgram.fact_rename in r1;cbn [map] in r1.
 eapply transitivity;[|exact ev];apply symmetry.
 eapply ArithmeticRawReplacementFunctionLeaves.variable_value;[exact (original_model _ _ mk1)|exact mr1| | |].
 - eapply ArithmeticFactTransport.transport;[|exact nat0];split;[exact ae|split;[apply eq_reflexivity|exact tt]].
 - eapply ArithmeticSharedEnvironmentCarrier.get_to_raw;[apply reflexive|apply reflexive|exact (original_model _ _ mk1)|exact (original_model _ _ mk1)|
   exact (worker_model _ _ mk1)|exact mr1|]. eapply ArithmeticFactTransport.transport;[|exact get0];split;[exact ee|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]].
 - unfold up;rewrite ArithmeticArgumentPruning.unary_rename in r1;exact r1.
Defined.
Definition variable G K T p n E a x v z (mk:derives G (conditions K)) (mr:derives G (raw_model K T)) (mp:derives G (frame p))
 (env0:derives G (en K n E)) (r:derives G (rr (worker_bound K) T n E (unary TVar a) x))
 (w:derives G (wr K one n E (unary TVar a) v)) (o:derives G (obs p n x z)):derives G (Eq v z).
Proof. eapply pinned;[exact mk|exact mp|exact env0|exact w|exact o|exact (variable_equal _ _ _ _ _ _ _ _ mk mr r w)]. Defined.
End ArithmeticFusedOuterPassLeaves.
Print Assumptions ArithmeticFusedOuterPassLeaves.sort.
Print Assumptions ArithmeticFusedOuterPassLeaves.variable.
