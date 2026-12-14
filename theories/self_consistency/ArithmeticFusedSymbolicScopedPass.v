(** Recover a literal ordinary pass and its destination scope from a scoped
    decorated pass. The ordinary tables and their accepted output are built
    from the input scope before comparison with the decorated pass. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticProjectedRawInput
 ArithmeticParallelPassModels ArithmeticParallelPassData ArithmeticParallelPassExistence ArithmeticParallelPassInduction ArithmeticParallelPassBounds
 ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum ArithmeticWorkerBodyParallelProgram ArithmeticFusedZeroFrameProvider
 ArithmeticSourceModelWitnesses ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticLiftedPassFunctionality ArithmeticFusedSymbolicSweepErasure.
Module ArithmeticFusedSymbolicScopedPass.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation rn:=rename_term. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen.
Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables. Local Abbreviation shared:=ArithmeticTypedSourceParallelContractum.shared.
Definition fresh G n t Z (st:sc G n t)
 (use:forall J f q v,mv G J f->derives J (frame q)->derives J (actual q (rn f n)(rn f t)v)->sc J (rn f n)v->
 derives J (rename_formula f Z)):derives G Z.
Proof.
 pose (w:=Add n t). eapply (ArithmeticParallelPassModels.all_tables G w);intros J f p m _ P;pose (B:=rn f w).
 pose (q:=shared B p);pose proof (ArithmeticTypedSourceParallelContractum.shared_model J B p P) as qm.
 destruct (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m st) as [W [R [mr ss]]].
 pose (small:=reflexive J B).
 pose proof (ArithmeticParallelPassInduction.total J B p (rn f n)(rn f t) P small
    (ArithmeticParallelPassExistence.scoped J W R B p (rn f n)(rn f t) mr P small ss)) as next.
 eapply (ArithmeticParallelPassData.open_result _ _ _ _ _ _ next);intros K g v carry result.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;pose proof (carry _ qm) as qf;rewrite frame_rename in qf.
 pose proof (and_right _ _ _ result) as node;pose proof (and_left _ _ _ node) as pass.
 pose proof (and_left _ _ _ (and_right _ _ _ node)) as scope.
 pose proof (carry _ P) as ready;rewrite ArithmeticParallelPassBounds.ready_rename in ready.
 pose (scope_model:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready))).
 eapply (use K (fun i=>g(f i))(ren g q) v (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ m carry) qf).
 - change (derives K (ArithmeticWorkerBodyParallelProgram.pass (rn g (ArithmeticParallelPassBounds.runs B))(rn g (p 4))(rn (fun i=>g(f i)) n)(rn (fun i=>g(f i)) t)v)).
   rewrite ArithmeticParallelPassBounds.runs_rename,<-(rename_term_comp n g f),<-(rename_term_comp t g f);exact pass.
 - exists (ArithmeticParallelPassBounds.scopes (rn g B)),(rn g (p 2));split;[exact scope_model|rewrite <-(rename_term_comp n g f);exact scope].
Defined.
Theorem realize G p n t l u a Z (T:derives G (tables p))(M:derives G (model (p 3)(p 2)(Succ(p 3))))
 (H:derives G (seen p n t l u a))(st:sc G n t)
 (use:forall J f q,mv G J f->derives J (frame q)->derives J (actual q (rn f n)(rn f t)(rn f u))->
 sc J (rn f n)(rn f u)->derives J (rename_formula f Z)):derives G Z.
Proof.
 eapply (fresh G n t Z st);intros J f q v m mq av sv.
 pose proof (m _ T) as tp;unfold tables in tp;cbn [rename_formula] in tp;rewrite ArithmeticLiftedPassProgram.model_ren in tp.
 pose proof (m _ M) as mp;rewrite model_rename in mp;pose proof (m _ H) as hh;rewrite ArithmeticLiftedPassFunctionality.seen_ren in hh.
 pose (E:=symmetry _ _ _ (ArithmeticFusedSymbolicSweepErasure.agree J (ren f p) q _ _ _ _ _ v
 (and_intro _ _ _ tp (and_intro _ _ _ mp mq)) hh (or_right _ _ _ av))).
 eapply (use J f q m mq).
 - eapply (ArithmeticFactTransport.transport _ _ _ Context [rn f n;rn f t;v]);[repeat split;first [apply eq_reflexivity|exact E]|exact av].
 - destruct sv as [W [R [mr ss]]];exists W,R;split;[exact mr|].
   eapply (ArithmeticFactTransport.transport _ _ _ Scope [rn f n;v]);[repeat split;first [apply eq_reflexivity|exact E]|exact ss].
Qed.
End ArithmeticFusedSymbolicScopedPass.
Print Assumptions ArithmeticFusedSymbolicScopedPass.realize.
