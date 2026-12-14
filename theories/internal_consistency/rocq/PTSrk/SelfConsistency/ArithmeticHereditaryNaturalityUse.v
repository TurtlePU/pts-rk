(** Instantiation of the bounded joint invariant at actual target worker facts.
    Every quantified target field is bounded by that fact; the cutoff is bounded
    by its target context field. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticInductionSyntax ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCallBounds ArithmeticCallArguments ArithmeticFiniteComprehension ArithmeticFiniteSets ArithmeticFiniteSetActions ArithmeticRememberedInvariant ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalitySyntax.
Module ArithmeticHereditaryNaturalityUse.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallArguments.ArithmeticCallArguments ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSets.ArithmeticFiniteSets ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticRememberedInvariant.ArithmeticRememberedInvariant ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalitySyntax.ArithmeticHereditaryNaturalitySyntax.
Definition mapped_use G P r n E t v k F w
 (HI:derives G (replace_result P r n E t v)) (BV:derives G (Le v (worker_bound P)))
 (HK:derives G (Le k n))
 (HE:derives G (mapped P k E F))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;Succ n;F;t;w])) : derives G (shifted P k v w).
Proof.
 pose proof (imp_elim _ _ _ HI BV) as H0.
 pose proof (and_left _ _ _ H0) as H1.
 assert (BK:derives G (Le k (worker_bound P))).
 { eapply transitive;[exact HK|];apply forget_successor,reflects;exact (field_bound G _ _ (slot Replace) [r;Succ n;F;t;w] 1 HF). }
 pose (a:=fun i=>match i with 0=>w|1=>F|_=>k end).
 assert (HB:forall i,i<3->derives G (Le (a i) (worker_bound P))).
 { intros [|[|[|i]]] Hi;try lia;unfold a.
  - apply reflects;exact (field_bound G _ _ (slot Replace) [r;Succ n;F;t;w] 4 HF).
  - apply reflects;exact (field_bound G _ _ (slot Replace) [r;Succ n;F;t;w] 2 HF).
  - exact BK.
 }
 pose proof (assigned 3 G (worker_bound P) _ a HB H1) as H;rewrite mapped_point_subst,parameters_assign,!assign_up in H.
 apply (imp_elim _ _ _ H) in HK.
 clear H;rename HK into H.
 apply (imp_elim _ _ _ H) in HE.
 clear H;rename HE into H.
 apply (imp_elim _ _ _ H) in HF.
 clear H;rename HF into H.
 exact H.
Defined.
Definition aligned_use G P r n E t v k F s w
 (HI:derives G (replace_result P r n E t v)) (BV:derives G (Le v (worker_bound P)))
 (HK:derives G (Le k n))
 (HE:derives G (aligned P (Succ k) k E F))
 (HS:derives G (shifted P (Succ k) t s))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;Succ n;F;s;w])) : derives G (shifted P k v w).
Proof.
 pose proof (imp_elim _ _ _ HI BV) as H0.
 pose proof (and_right _ _ _ H0) as H1.
 assert (BK:derives G (Le k (worker_bound P))).
 { eapply transitive;[exact HK|];apply forget_successor,reflects;exact (field_bound G _ _ (slot Replace) [r;Succ n;F;s;w] 1 HF). }
 pose (a:=fun i=>match i with 0=>w|1=>s|2=>F|_=>k end).
 assert (HB:forall i,i<4->derives G (Le (a i) (worker_bound P))).
 { intros [|[|[|[|i]]]] Hi;try lia;unfold a.
  - apply reflects;exact (field_bound G _ _ (slot Replace) [r;Succ n;F;s;w] 4 HF).
  - apply reflects;exact (field_bound G _ _ (slot Replace) [r;Succ n;F;s;w] 3 HF).
  - apply reflects;exact (field_bound G _ _ (slot Replace) [r;Succ n;F;s;w] 2 HF).
  - exact BK.
 }
 pose proof (assigned 4 G (worker_bound P) _ a HB H1) as H;rewrite aligned_point_subst,parameters_assign,!assign_up in H.
 apply (imp_elim _ _ _ H) in HK.
 clear H;rename HK into H.
 apply (imp_elim _ _ _ H) in HE.
 clear H;rename HE into H.
 apply (imp_elim _ _ _ H) in HS.
 clear H;rename HS into H.
 apply (imp_elim _ _ _ H) in HF.
 clear H;rename HF into H.
 exact H.
Defined.
Definition apply_use G P r n f u v k g z w
 (HI:derives G (apply_result P r n f u v)) (BV:derives G (Le v (worker_bound P)))
 (HK:derives G (Le k n))
 (HS:derives G (shifted P k f g))
 (HU:derives G (shifted P k u z))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Apply) [r;Succ n;g;z;w])) : derives G (shifted P k v w).
Proof.
 pose proof (imp_elim _ _ _ HI BV) as H0.
 rename H0 into H1.
 assert (BK:derives G (Le k (worker_bound P))).
 { eapply transitive;[exact HK|];apply forget_successor,reflects;exact (field_bound G _ _ (slot Apply) [r;Succ n;g;z;w] 1 HF). }
 pose (a:=fun i=>match i with 0=>w|1=>z|2=>g|_=>k end).
 assert (HB:forall i,i<4->derives G (Le (a i) (worker_bound P))).
 { intros [|[|[|[|i]]]] Hi;try lia;unfold a.
  - apply reflects;exact (field_bound G _ _ (slot Apply) [r;Succ n;g;z;w] 4 HF).
  - apply reflects;exact (field_bound G _ _ (slot Apply) [r;Succ n;g;z;w] 3 HF).
  - apply reflects;exact (field_bound G _ _ (slot Apply) [r;Succ n;g;z;w] 2 HF).
  - exact BK.
 }
 pose proof (assigned 4 G (worker_bound P) _ a HB H1) as H;rewrite apply_point_subst,parameters_assign,!assign_up in H.
 apply (imp_elim _ _ _ H) in HK.
 clear H;rename HK into H.
 apply (imp_elim _ _ _ H) in HS.
 clear H;rename HS into H.
 apply (imp_elim _ _ _ H) in HU.
 clear H;rename HU into H.
 apply (imp_elim _ _ _ H) in HF.
 clear H;rename HF into H.
 exact H.
Defined.
Definition substitute_use G P r m n t u v k s z w
 (HI:derives G (substitute_result P r m n t u v)) (BV:derives G (Le v (worker_bound P)))
 (HK:derives G (Le k n))
 (HZ:derives G (Eq m Zero))
 (HS:derives G (shifted P (Succ k) t s))
 (HU:derives G (shifted P k u z))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot SubstituteForm) [r;Zero;Succ n;s;z;w])) : derives G (shifted P k v w).
Proof.
 pose proof (imp_elim _ _ _ HI BV) as H0.
 rename H0 into H1.
 assert (BK:derives G (Le k (worker_bound P))).
 { eapply transitive;[exact HK|];apply forget_successor,reflects;exact (field_bound G _ _ (slot SubstituteForm) [r;Zero;Succ n;s;z;w] 2 HF). }
 pose (a:=fun i=>match i with 0=>w|1=>z|2=>s|_=>k end).
 assert (HB:forall i,i<4->derives G (Le (a i) (worker_bound P))).
 { intros [|[|[|[|i]]]] Hi;try lia;unfold a.
  - apply reflects;exact (field_bound G _ _ (slot SubstituteForm) [r;Zero;Succ n;s;z;w] 5 HF).
  - apply reflects;exact (field_bound G _ _ (slot SubstituteForm) [r;Zero;Succ n;s;z;w] 4 HF).
  - apply reflects;exact (field_bound G _ _ (slot SubstituteForm) [r;Zero;Succ n;s;z;w] 3 HF).
  - exact BK.
 }
 pose proof (assigned 4 G (worker_bound P) _ a HB H1) as H;rewrite substitute_point_subst,parameters_assign,!assign_up in H.
 apply (imp_elim _ _ _ H) in HZ.
 clear H;rename HZ into H.
 apply (imp_elim _ _ _ H) in HK.
 clear H;rename HK into H.
 apply (imp_elim _ _ _ H) in HS.
 clear H;rename HS into H.
 apply (imp_elim _ _ _ H) in HU.
 clear H;rename HU into H.
 apply (imp_elim _ _ _ H) in HF.
 clear H;rename HF into H.
 exact H.
Defined.
End ArithmeticHereditaryNaturalityUse.
Print Assumptions ArithmeticHereditaryNaturalityUse.aligned_use.
Print Assumptions ArithmeticHereditaryNaturalityUse.substitute_use.
