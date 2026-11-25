(** Two consecutive functional positions require at least two grades.
    At rank one a returned lambda with a functional next argument therefore
    comes from a literal source lambda, even when the environment contains functions. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSingleSetup
 ArithmeticTypedLiftSetup ArithmeticTypedProductGrades ArithmeticTypedReplacementSyntax ArithmeticWorkerBodyParallelResetGrade ArithmeticFusedFunctionalArgument
 ArithmeticFusedReturnedClassifier ArithmeticFusedReturnedDescent ArithmeticFusedBinderAssembly.
Module ArithmeticFusedFunctionalReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation two:=(Succ one).
Local Abbreviation next:=ArithmeticFusedFunctionalArgument.next.
Local Abbreviation Q:=ArithmeticTypedSingleSetup.source.
Local Abbreviation md:=ArithmeticTypedSingleSetup.conditions.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation sort:=(unary TSort).
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation grd:=ArithmeticFusedBinderAssembly.grade.
Local Abbreviation res P N J B:=(ArithmeticTypedReplacementSyntax.result P J B (worker_bound N) (worker_table N)).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in get T].
Definition min_grade G H n D A t X Z U v j (F:derives G (next H n D A t X Z U v j)):derives G (Le two j).
Proof.
 eapply (eliminate 5 (normal_bound (Q H)));[|exact F].
 match goal with |-derives (?P::?K) _=>pose proof (here K P) as p;pose proof (and_left _ _ _ p) as ext end.
 assert (b:derives _ (ArithmeticTypedProductGrades.bounds (Var 2) (Var 0) (ArithmeticClauseFormula.up 5 j))) by (get ext).
 eapply transitive;[eapply ArithmeticSuccessorDeductions.successor_monotone;get p|eapply and_left;exact b].
Qed.
Theorem previous G P N H B q k C n D E t T c j A body X Z U v (M:derives G (md H)) (MN:derives G (conditions N))
 (T0:derives G (res P N (Q H) B q k C n D E t T)) (S0:derives G (res P N (Q H) B q k C n D E T (sort c)))
 (R:derives G (replaced N q n E t (lam A body))) (RV:derives G (replaced N q n E T (pi X Z))) (NC:derives G (grd (Q H) c j))
 (TU:derives G (typing (Q H) n D (lam U v) X)) (NU:derives G (nf (Q H) n (lam U v))):derives G (next H n D A body X Z U v j).
Proof.
 pose proof (ArithmeticTypedLiftSetup.source_model _ _ (ArithmeticTypedSingleSetup.models _ _ M)) as mq.
 pose proof (ArithmeticFusedReturnedClassifier.exact_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MN T0 R RV) as pair.
 eapply ArithmeticFusedFunctionalArgument.functional;[exact M|eapply and_right;exact pair|exact TU|exact NU|].
 eapply ArithmeticFusedReturnedClassifier.returned;[exact MN|exact mq|exact T0|exact S0|exact R|exact RV|exact NC].
Qed.
Theorem rank_one_origin G P N H B k C n D E t T c j A body X Z U v (M:derives G (md H)) (MP:derives G (conditions P)) (MN:derives G (conditions N))
 (ST:derives G (typing P k C T (sort c))) (NS:derives G (grd P c j)) (NC:derives G (grd (Q H) c j))
 (T0:derives G (res P N (Q H) B one k C n D E t T)) (S0:derives G (res P N (Q H) B one k C n D E T (sort c)))
 (R:derives G (replaced N one n E t (lam A body))) (RV:derives G (replaced N one n E T (pi X Z)))
 (TU:derives G (typing (Q H) n D (lam U v) X)) (NU:derives G (nf (Q H) n (lam U v))):derives G (lambda t).
Proof.
 pose proof (previous _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M MN T0 S0 R RV NC TU NU) as got.
 pose proof (min_grade _ _ _ _ _ _ _ _ _ _ _ got) as lower.
 eapply or_elim;[apply (classical _ (lambda t))|apply here|apply false_elim].
 assert (cl:derives (Not (lambda t)::G) (classified P one k C T)) by (eapply (ArithmeticFusedReturnedDescent.changed _ P N (Q H) B);[apply under;exact MN|apply under;exact R|apply under;exact T0|apply here]).
 eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
 eapply transitive;[apply under;exact lower|eapply ArithmeticFusedReturnedDescent.grade_limit;[apply under;exact MP|apply under;exact ST|apply under;exact NS|exact cl]].
Qed.
End ArithmeticFusedFunctionalReturn.
Print Assumptions ArithmeticFusedFunctionalReturn.previous.
Print Assumptions ArithmeticFusedFunctionalReturn.rank_one_origin.
