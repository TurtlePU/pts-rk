(** For a fixed optional edge t to u, compare all deterministic observations
    of t in a second finite graph. Their values must be reachable from u by
    one optional pass in the comparison graph. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTermTowerBounds ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticCallSyntax ArithmeticWorkerBodyParallelProgram ArithmeticSuperdevelopment ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionCases ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticParallelPassUniquenessSyntax ArithmeticPositiveMonotonicity ArithmeticSuperdevelopmentTriangleNode.
Module ArithmeticSuperdevelopmentTriangleSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Import ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation pass:=ArithmeticWorkerBodyParallelProgram.pass.
Local Abbreviation query:=ArithmeticWorkerBodyParallelProgram.query.
Local Abbreviation obs:=ArithmeticParallelPassObservation.obs.
Local Abbreviation radius:=ArithmeticParallelPassViewSyntax.radius.
Definition greedy (p:nat->term) i:=p (6+i).
Definition data_bound (p:nat->term):=Add (p 0) (radius (greedy p)).
Definition limit (p:nat->term):=ArithmeticTermTowerBounds.iterate 80 (data_bound p).
Definition setup (p:nat->term):=And (ArithmeticSuperdevelopmentSubstitutionCases.checked p)
 (And (ArithmeticParallelPassObservation.frame (greedy p))
 (And (ArithmeticSuperdevelopment.model (p 4) (p 2) (p 3) (p 5))
 (And (Le (Succ (greedy p 2)) (p 3))
 (And (ArithmeticPositiveMonotonicity.included (greedy p 1) (p 2) (Succ (greedy p 2))) (Le (limit p) (p 4)))))).
Lemma setup_rename p f:rename_formula f (setup p)=setup (ren f p).
Proof. unfold setup,limit,data_bound;cbn [rename_formula];rewrite ArithmeticSuperdevelopmentSubstitutionCases.checked_rename,ArithmeticParallelPassObservation.frame_rename,ArithmeticSuperdevelopment.model_rename,ArithmeticPositiveMonotonicity.included_rename,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma setup_ext p q (E:forall i,p i=q i):setup p=setup q.
Proof. unfold setup,ArithmeticSuperdevelopmentSubstitutionCases.checked,ArithmeticParallelPassObservation.frame,limit,data_bound,ArithmeticParallelPassViewSyntax.radius,greedy;repeat rewrite E;reflexivity. Qed.
Definition point p n t u v:=Imp (obs (greedy p) n t v) (pass (p 4) (p 5) n u v).
Definition claim p n t u:=alls 1 (radius (greedy p)) (point (ren S p) (shift_term n) (shift_term t) (shift_term u) (Var 0)).
Lemma point_rename p n t u v f:rename_formula f (point p n t u v)=point (ren f p) (rename_term f n) (rename_term f t) (rename_term f u) (rename_term f v).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticParallelPassObservation.obs_rename,ArithmeticWorkerBodyParallelProgram.pass_rename;reflexivity. Qed.
Lemma point_subst p n t u v f:subst_formula f (point p n t u v)=point (sub f p) (subst_term f n) (subst_term f t) (subst_term f u) (subst_term f v).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticParallelPassObservation.obs_subst,ArithmeticWorkerBodyParallelProgram.pass_subst;reflexivity. Qed.
Lemma point_ext p q n t u v (E:forall i,p i=q i):point p n t u v=point q n t u v.
Proof. unfold point;rewrite (ArithmeticParallelPassUniquenessSyntax.obs_ext (greedy p) (greedy q) n t v (fun i=>E (6+i))),(E 4),(E 5);reflexivity. Qed.
Definition triangle:motive.
Proof. refine (Motive claim _ _ _ _).
 - intros;apply alls_bounded,bounded_imp;[apply ArithmeticParallelPassObservation.obs_bounded|apply fact_bounded].
 - intros p q n t u E;unfold claim,radius,greedy;rewrite (E (6+0)),(E (6+4));f_equal;apply point_ext;intro i;unfold ren;rewrite E;reflexivity.
 - intros;unfold claim;rewrite all_block_rename,point_rename,!rename_shift.
   f_equal;apply point_ext;intro i;unfold ren;apply rename_shift.
 - intros;unfold claim;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!ArithmeticDigitSubstitution.lift_shift.
   f_equal;apply point_ext;intro i;unfold sub,ren;apply ArithmeticDigitSubstitution.lift_shift.
Defined.
Definition use G p n t u v (C:derives G (claim p n t u)) (O:derives G (obs (greedy p) n t v)):derives G (pass (p 4) (p 5) n u v).
Proof.
 pose (a:=fun _:nat=>v).
 assert (B:forall i,i<1->derives G (Le (a i) (radius (greedy p)))) by (intros;exact (ArithmeticParallelPassViewSyntax.field G (greedy p) n t v 2 O)).
 pose proof (assigned 1 G (radius (greedy p)) _ a B C) as E;rewrite point_subst in E.
 change (derives G (point (sub (assign 1 a) (ren S p)) (subst_term (assign 1 a) (up 1 n)) (subst_term (assign 1 a) (up 1 t)) (subst_term (assign 1 a) (up 1 u)) v)) in E.
 rewrite !assign_up,(point_ext _ p _ _ _ _ (fun i=>assign_up 1 a (p i))) in E;exact (imp_elim _ _ _ E O).
Defined.
Definition query_room G p n t u (C:derives G (Le (limit p) (p 4)))
 (N:derives G (Le n (data_bound p))) (T:derives G (Le t (data_bound p))) (U:derives G (Le u (data_bound p))):derives G (Le (query n t u) (p 4)).
Proof.
 pose (a:=fun i=>match i with 0=>n|1=>t|_=>u end).
 assert (H:forall i,derives G (Le (a i) (data_bound p))) by (intros [|[|i]];assumption).
 pose proof (ArithmeticTermTowerBounds.expression_bound (query (Var 0) (Var 1) (Var 2)) G a (data_bound p) H) as B.
 eapply transitive;[exact B|eapply transitive with (t:=limit p);[eapply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia|exact C]].
Defined.
End ArithmeticSuperdevelopmentTriangleSyntax.
Print Assumptions ArithmeticSuperdevelopmentTriangleSyntax.use.
