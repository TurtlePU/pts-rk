(** Apply the acyclic model instance to an environment in its original
    target model. Enlargement is derived, including its computation and typing. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedEnvironmentCompletion ArithmeticTypedEnvironmentCarrier ArithmeticTypedDestinationCarriers
 ArithmeticTypedDestinationEnlargement ArithmeticTypedLiftSetup ArithmeticTypedLiftOperations
 ArithmeticTypedLiftConstruction ArithmeticTypedLiftModelLimits.
Module ArithmeticTypedLiftInstantiated.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedLiftModelLimits.ArithmeticTypedLiftModelLimits.
Definition construct G P Q a r k C n D E A Anew b bv
 (HM:derives G (ArithmeticTypedLiftSetup.conditions (instance P Q a)))
 (MQ:derives G (conditions Q))
 (HE:derives G (ArithmeticTypedEnvironmentCompletion.complete P Q r k C n D E))
 (HT:derives G (typing P k C A (unary TSort b)))
 (NA:derives G (ArithmeticHereditaryNormalSyntax.normal P k A))
 (HN:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [b;bv]))
 (HW:derives G (replaced Q r n E A Anew))
 (HD:derives G (typing Q n D Anew (unary TSort b))) :
 derives G (ArithmeticTypedLiftConstruction.result (instance P Q a) r k C n D E A Anew).
Proof.
 pose proof (ArithmeticTypedLiftOperations.old_target_model G (instance P Q a) HM) as MJ.
 eapply ArithmeticTypedLiftConstruction.construct;
 [exact HM| |exact HT|exact NA|exact HN| |].
 - eapply (ArithmeticTypedDestinationEnlargement.destination_enlarge G P Q (enlarged_instance P Q a));
   [exact MQ|exact MJ|apply enlarged_syntax|apply enlarged_normal|apply enlarged_worker|apply enlarged_entry|exact HE].
 - eapply (ArithmeticTypedDestinationCarriers.worker G Q (enlarged_instance P Q a) ArithmeticHereditaryProgram.Replace);
   [exact MQ|exact MJ|apply enlarged_syntax|apply enlarged_worker|exact HW].
 - eapply (ArithmeticTypedEnvironmentCarrier.typing_inclusion G Q (enlarged_instance P Q a));
   [exact MQ|exact MJ|apply enlarged_syntax|apply enlarged_normal|exact HD].
Defined.
End ArithmeticTypedLiftInstantiated.
Print Assumptions ArithmeticTypedLiftInstantiated.construct.
