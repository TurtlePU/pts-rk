(** Actual fresh and successor lookups of a single-substitution environment.
    The successor value is obtained from its identity, without enlarging the
    identity model or assuming lookup totality in the final model. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram
 ArithmeticHereditaryCarrier ArithmeticHereditaryConstructors ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNaturalitySetup ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax
 ArithmeticIdentityReplaceOperations ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax
 ArithmeticWorkerConstructionOperations ArithmeticEnvironmentLookupShiftConstruction
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSingleReplacement.
Module ArithmeticTypedSingleLookups.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallBounds.ArithmeticCallBounds ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax.ArithmeticWorkerConstructionSyntax.
Definition source_identity G P I n E i a
 (MP:derives G (conditions P)) (MI:derives G (ArithmeticIdentityReplaceSetup.conditions I))
 (CI:derives G (Le (ArithmeticIdentityReplaceSetup.syntax_bound I) (ArithmeticHereditaryNormalSetup.syntax_bound (source P))))
 (WI:derives G (Le (ArithmeticIdentityReplaceSetup.worker_bound I) (worker_bound P)))
 (BN:derives G (Le n (ArithmeticIdentityReplaceSetup.normal_bound I)))
 (HI:derives G (ArithmeticIdentityReplaceSyntax.identity I n E))
 (HN:derives G (fact (ArithmeticIdentityReplaceSetup.syntax_table I) (Succ (ArithmeticIdentityReplaceSetup.syntax_bound I)) Natural [a;i]))
 (BI:derives G (Le (Succ i) n)) :
 derives G (ArithmeticTypedEnvironmentSyntax.get (source P) E i (unary TVar a)).
Proof.
 eapply ArithmeticHereditaryCarrier.two_model_fact;
 [exact WI|exact CI|exact (ArithmeticIdentityReplaceSetup.original_model G I MI)|
  exact (ArithmeticHereditaryNormalSetup.original_model G (source P) (source_conditions G P MP))|
  exact (ArithmeticIdentityReplaceSetup.worker_model G I MI)|
  exact (ArithmeticHereditaryNormalSetup.worker_model G (source P) (source_conditions G P MP))|].
 exact (ArithmeticIdentityReplaceOperations.lookup G I n E i a MI BN HI HN BI).
Defined.
Definition head_capacity G P K (MP:derives G (conditions P))
 (CW:derives G (Le (destination_bound P) (ArithmeticHereditaryNormalSetup.worker_bound K))) :
 derives G (Le (ArithmeticEnvironmentLookupShiftConstruction.limit (range_bound P)) (ArithmeticHereditaryNormalSetup.worker_bound K)).
Proof.
 eapply transitive;[exact (ArithmeticHereditaryNaturalitySetup.lookup_capacity G (transport P) (transport_conditions G P MP))|].
 eapply transitive;[exact (lookup_cover G P MP)|exact CW].
Defined.
Definition fresh G P K n E u
 (MP:derives G (conditions P)) (MK:derives G (ArithmeticHereditaryNormalSetup.conditions K))
 (CW:derives G (Le (destination_bound P) (ArithmeticHereditaryNormalSetup.worker_bound K)))
 (HR:derives G (rooted P n (binary GExtend E u))) :
 derives G (ArithmeticTypedEnvironmentSyntax.get K (binary GExtend E u) Zero u).
Proof.
 pose proof (ArithmeticWorkerConstructionOperations.state_bound G P n (binary GExtend E u) MP HR) as BF.
 eapply ArithmeticHereditaryConstructors.get_zero;
 [exact (ArithmeticHereditaryNormalSetup.worker_model G K MK)|].
 eapply ArithmeticEnvironmentLookupShiftConstruction.head_bound;
 [exact BF|apply zero|eapply transitive;[apply forget_successor,second_bound|exact BF]|exact (head_capacity G P K MP CW)].
Defined.
Definition successor G P K n E u i v
 (MP:derives G (conditions P)) (MK:derives G (ArithmeticHereditaryNormalSetup.conditions K))
 (CB:derives G (Le (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P)) (ArithmeticHereditaryNormalSetup.syntax_bound K)))
 (CW:derives G (Le (destination_bound P) (ArithmeticHereditaryNormalSetup.worker_bound K)))
 (HR:derives G (rooted P n (binary GExtend E u)))
 (HG:derives G (ArithmeticTypedEnvironmentSyntax.get (source P) E i v)) :
 derives G (ArithmeticTypedEnvironmentSyntax.get K (binary GExtend E u) (Succ i) v).
Proof.
 eapply ArithmeticHereditaryConstructors.get_successor;
 [exact (ArithmeticHereditaryNormalSetup.worker_model G K MK)| |].
 - apply (ArithmeticTypedSingleReplacement.export G P K ArithmeticHereditaryProgram.EnvGet [E;i;v] MP MK CB CW).
   apply ArithmeticWorkerConstructionOperations.export_destination;[exact MP|].
   apply ArithmeticWorkerConstructionOperations.export_source;[exact MP|exact HG].
 - eapply ArithmeticEnvironmentLookupShiftConstruction.head_bound.
   + exact (ArithmeticWorkerConstructionOperations.state_bound G P n (binary GExtend E u) MP HR).
   + eapply transitive;[apply successor_monotone;exact (ArithmeticWorkerConstructionOperations.source_field G P ArithmeticHereditaryProgram.EnvGet [E;i;v] 1 HG)|].
     eapply transitive;[apply successor_right,reflexive|exact (source_ambient_cover G P MP)].
   + eapply transitive;[exact (ArithmeticWorkerConstructionOperations.source_field G P ArithmeticHereditaryProgram.EnvGet [E;i;v] 2 HG)|exact (ArithmeticWorkerConstructionOperations.source_worker_cover G P MP)].
   + exact (head_capacity G P K MP CW).
Defined.
End ArithmeticTypedSingleLookups.
Print Assumptions ArithmeticTypedSingleLookups.source_identity.
Print Assumptions ArithmeticTypedSingleLookups.successor.
