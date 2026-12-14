(** If a rank-one replacement turns a neutral operator into a function,
    its actual application is computed by the complete zero worker. A
    previously computed classifier can supply the operator's sort. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSingleSetup ArithmeticTypedLiftSetup
 ArithmeticTypedLambdaBody ArithmeticTypedReplacementSyntax ArithmeticFusedZeroHead ArithmeticFusedReturnedClassifier ArithmeticFusedReturnedDescent
 ArithmeticFusedFunctionalRankTwo ArithmeticFusedBinderAssembly ArithmeticFusedRankOneBeta ArithmeticFusedWorkerStep ArithmeticJointBetaInputs.
Module ArithmeticFusedActiveRankOne.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation src:=ArithmeticTypedSingleSetup.source.
Local Abbreviation dst:=ArithmeticTypedSingleSetup.target.
Local Abbreviation young:=ArithmeticTypedSingleSetup.new_source.
Local Abbreviation md:=ArithmeticTypedSingleSetup.conditions.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation app:=(binary TApp).
Local Abbreviation sort:=(unary TSort).
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation grd:=ArithmeticFusedBinderAssembly.grade.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation done N n D U v B z:=(ArithmeticFusedWorkerStep.completed N (ArithmeticFusedRankOneBeta.output n v B z) Zero n D U v B z).
Local Abbreviation res P N J B:=(ArithmeticTypedReplacementSyntax.result P J B (worker_bound N)(worker_table N)).
Local Ltac eqs:=repeat first [split|apply eq_reflexivity|assumption|exact tt].
Section Current.
Context (G:list formula) (P N J:parameters) (H:ArithmeticTypedSingleSetup.parameters)
 (cap k C n D E t T A body X Z arg c j:term)
 (M:derives G (md H)) (MP:derives G (conditions P)) (MN:derives G (conditions N)) (MJ:derives G (conditions J))
 (Pay:derives G (ArithmeticFusedRankOneBeta.room (young H)(dst H) J n D A body A Z arg))
 (T0:derives G (res P N (src H) cap one k C n D E t T))
 (S0:derives G (res P N (src H) cap one k C n D E T (sort c)))
 (R:derives G (replaced N one n E t (lam A body))) (RV:derives G (replaced N one n E T (pi X Z)))
 (ST:derives G (typing P k C T (sort c))) (NS:derives G (grd P c j)) (NC:derives G (grd (src H) c j))
 (TA:derives G (typing (src H) n D arg X)) (NA:derives G (nf (src H) n arg)).
Theorem fresh (NL:derives G (Not (lambda t))):derives G (done J n D A body Z arg).
Proof.
 pose proof (ArithmeticTypedLiftSetup.source_model _ _ (ArithmeticTypedSingleSetup.models _ _ M)) as mq.
 pose proof (ArithmeticFusedReturnedDescent.changed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MN R T0 NL) as cl.
 pose proof (ArithmeticFusedReturnedDescent.grade_limit _ _ _ _ _ _ _ _ MP ST NS cl) as near.
 pose proof (ArithmeticFusedReturnedClassifier.exact_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MN T0 R RV) as pair.
 pose proof (and_left _ _ _ pair) as tf;pose proof (and_right _ _ _ pair) as no.
 pose proof (ArithmeticFusedZeroHead.children _ _ ArithmeticBinaryConstructors.LamNode n A body mq no) as kids.
 pose proof (ArithmeticTypedLambdaBody.body _ _ _ _ _ n D A body X Z (normal_model _ _ mq) (and_left _ _ _ kids) tf) as bind.
 pose proof (and_left _ _ _ bind) as eq.
 eapply (ArithmeticFusedFunctionalRankTwo.inner G H J n D A body (pi X Z) Z arg j);[|exact near|].
 - constructor;[exact M|exact MJ|exact Pay|exact no| | |exact NA].
   + apply ArithmeticBinaryConstructors.binary_equal;[apply symmetry;exact eq|apply eq_reflexivity].
   + apply symmetry in eq;eapply ArithmeticFactTransport.transport;[|exact TA];eqs.
 - eapply ArithmeticFusedReturnedClassifier.returned;[exact MN|exact mq|exact T0|exact S0|exact R|exact RV|exact NC].
Qed.
Theorem application u (normal:derives G (nf P k (app t u))):derives G (done J n D A body Z arg).
Proof. apply fresh;exact (ArithmeticJointBetaInputs.source_not_lambda _ _ _ _ _ MP normal). Qed.
End Current.
End ArithmeticFusedActiveRankOne.
Print Assumptions ArithmeticFusedActiveRankOne.application.
