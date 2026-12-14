(** On a continued functional spine, the recorded formation sorts refer to
    the actual retained source codomain. For a function of grade at most a successor, the next sibling's domain
    lies below that successor and the source and returned codomain share their grade. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticTypedVariable ArithmeticContextInsertionSyntax ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypedProductGrades
 ArithmeticFusedBinderAssembly ArithmeticFusedReturnedProduct ArithmeticFusedReturnedOrigin ArithmeticFusedObservedReturn ArithmeticFusedZeroFrameWitnesses ArithmeticWorkerBodyParallelResetGrade.
Module ArithmeticFusedFlatGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module Old:=ArithmeticFusedReturnedOrigin.ArithmeticFusedReturnedOrigin.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation sort:=(unary TSort).
Local Abbreviation grd:=ArithmeticFusedBinderAssembly.grade.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in get T].
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition at_grade O Q k C n D A B X Z q r c j:=And (classified Q q n D X) (And (typing O (Succ k)(ext C A) B (sort c))
 (And (grd O c j) (And (Le j r) (And (typing Q (Succ n)(ext D X) Z (sort c)) (grd Q c j))))).
Definition bounded O Q k C n D A B X Z q r:=exists_block 2 (syntax_bound O) (at_grade (up_parameters 2 O)(up_parameters 2 Q)(up 2 k)(up 2 C)(up 2 n)(up 2 D)(up 2 A)(up 2 B)(up 2 X)(up 2 Z)(up 2 q)(up 2 r)(Var 1)(Var 0)).
Lemma at_grade_ren O Q k C n D A B X Z q r c j g:rename_formula g (at_grade O Q k C n D A B X Z q r c j)=at_grade (rename_parameters g O)(rename_parameters g Q)(rn g k)(rn g C)(rn g n)(rn g D)(rn g A)(rn g B)(rn g X)(rn g Z)(rn g q)(rn g r)(rn g c)(rn g j).
Proof. unfold at_grade,grd;cbn [rename_formula];rewrite classified_rename,!typing_rename,!ArithmeticCheckerFacts.fact_rename,!ArithmeticArgumentPruning.unary_rename,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma at_grade_sub O Q k C n D A B X Z q r c j g:subst_formula g (at_grade O Q k C n D A B X Z q r c j)=at_grade (subst_parameters g O)(subst_parameters g Q)(st g k)(st g C)(st g n)(st g D)(st g A)(st g B)(st g X)(st g Z)(st g q)(st g r)(st g c)(st g j).
Proof. unfold at_grade,grd;cbn [subst_formula];rewrite classified_subst,!typing_subst,!ArithmeticCheckerFacts.fact_subst,!ArithmeticTypedVariable.unary_subst,!ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma bounded_ren O Q k C n D A B X Z q r g:rename_formula g (bounded O Q k C n D A B X Z q r)=bounded (rename_parameters g O)(rename_parameters g Q)(rn g k)(rn g C)(rn g n)(rn g D)(rn g A)(rn g B)(rn g X)(rn g Z)(rn g q)(rn g r).
Proof. unfold bounded;rewrite ArithmeticBoundedClauseSyntax.block_rename,at_grade_ren,!up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Definition aligned G O Q k C n D A B X Z q r a0 b0 T B0 a i c j
 (F:derives G (Old.preserved O Q k C n D a0 b0 T r X Z B0 a i c j)) (P:derives G (Eq T (pi A B))) (L:derives G (Le r (Succ q))):derives G (bounded O Q k C n D A B X Z q r).
Proof.
 pose proof (and_left _ _ _ F) as src;pose proof (and_right _ _ _ F) as tgt;pose proof (and_left _ _ _ tgt) as dom;pose proof (and_right _ _ _ tgt) as cod.
 assert (orig:derives G (Eq T (pi a0 B0))) by (get src).
 assert (same:derives G (Eq (pi a0 B0)(pi A B))) by (eapply ArithmeticEquality.transitivity;[apply symmetry;exact orig|exact P]).
 pose proof (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ same) as ea;pose proof (ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ same) as eb.
 assert (ctx:derives G (Eq (ext C a0)(ext C A))) by (apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|exact ea]).
 assert (grades:derives G (ArithmeticTypedProductGrades.bounds i j r)) by (get src).
 assert (g0:derives G (Le i q)) by (apply ArithmeticDiscreteOrder.reflects;eapply transitive;[get grades|exact L]).
 assert (nb:derives G (grd O c j)) by (get src).
 unfold bounded;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>j|_=>c end)).
 - intros [|[|z]] hz;try lia;apply ArithmeticDiscreteOrder.reflects;first [exact (ArithmeticCheckerFacts.field_bound G _ _ Natural [c;j] 1 nb)|exact (ArithmeticCheckerFacts.field_bound G _ _ Natural [c;j] 0 nb)].
 - rewrite at_grade_sub,!parameters_assign,!ArithmeticLocalAssignments.assign_up;cbn [subst_term].
   unfold at_grade;apply and_intro;[eapply ArithmeticTypedEnvironment.class_intro;[get dom|exact g0|get dom]|apply and_intro].
   + eapply ArithmeticFactTransport.transport;[|exact (ltac:(get src):derives G (typing O (Succ k)(ext C a0) B0 (sort c)))];eqs.
   + apply and_intro;[exact nb|apply and_intro;[get grades|exact cod]].
Qed.
Definition from_result G O Q k C n D A B X Z q r a0 b0 T (F:derives G (Old.result O Q k C n D a0 b0 T r X Z))
 (P:derives G (Eq T (pi A B))) (L:derives G (Le r (Succ q))):derives G (bounded O Q k C n D A B X Z q r).
Proof.
 pose (w:=normal_bound O);pose proof (push 5 w G _ P) as pp;unfold raise in pp;cbn [rename_formula] in pp;rewrite ArithmeticBinaryConstructors.binary_rename in pp.
 pose proof (push 5 w G _ L) as ll;unfold raise in ll;cbn [rename_formula] in ll.
 eapply (eliminate 5 w);[|exact F];unfold raise;rewrite bounded_ren.
 eapply (aligned _ (up_parameters 5 O)(up_parameters 5 Q)(up 5 k)(up 5 C)(up 5 n)(up 5 D)(up 5 A)(up 5 B)(up 5 X)(up 5 Z)(up 5 q)(up 5 r)(up 5 a0)(up 5 b0)(up 5 T)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0));[apply here|apply under;exact pp|apply under;exact ll].
Qed.
Theorem descent G O Q k C n D A B X Z q r t T (F:derives G (Old.origin O Q k C n D t T r X Z))
 (P:derives G (Eq T (pi A B))) (L:derives G (Le r (Succ q))):derives G (bounded O Q k C n D A B X Z q r).
Proof.
 pose proof (push 2 t G _ P) as pp;unfold raise in pp;cbn [rename_formula] in pp;rewrite ArithmeticBinaryConstructors.binary_rename in pp.
 pose proof (push 2 t G _ L) as ll;unfold raise in ll;cbn [rename_formula] in ll.
 eapply (eliminate 2 t);[|exact F];unfold raise;rewrite bounded_ren.
 eapply (from_result _ (up_parameters 2 O)(up_parameters 2 Q)(up 2 k)(up 2 C)(up 2 n)(up 2 D)(up 2 A)(up 2 B)(up 2 X)(up 2 Z)(up 2 q)(up 2 r)(Var 1)(Var 0)(up 2 T));[do 2 eapply and_right;apply here|apply under;exact pp|apply under;exact ll].
Qed.
(** The grade-zero worker is the first instance of the uniform descent. *)
Definition actual O Q k C n D A B X Z:=at_grade O Q k C n D A B X Z Zero.
Definition result O Q k C n D A B X Z:=bounded O Q k C n D A B X Z Zero.
Definition inherited G O Q k C n D A B X Z:=descent G O Q k C n D A B X Z Zero.
End ArithmeticFusedFlatGrades.
Print Assumptions ArithmeticFusedFlatGrades.descent.
Print Assumptions ArithmeticFusedFlatGrades.inherited.
