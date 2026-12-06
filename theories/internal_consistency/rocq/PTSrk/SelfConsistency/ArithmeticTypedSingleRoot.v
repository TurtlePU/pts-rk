(** Build the cutoff-zero substitution as an extension of its small identity.
    The target carrier is chosen after the identity carrier, avoiding a cycle
    through the later worker root. No Push or root success is assumed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticModelCarrier ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryCarrier
 ArithmeticHereditaryConstructors ArithmeticHereditaryNormalSetup ArithmeticIdentityReplaceSetup
 ArithmeticIdentityReplaceSyntax ArithmeticIdentityReplaceOperations ArithmeticSingleEnvironmentBounds
 ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedEnvironmentRoots.
Module ArithmeticTypedSingleRoot.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup.
Definition source_fact G P I op xs
 (MP:derives G (conditions P)) (MI:derives G (ArithmeticIdentityReplaceSetup.conditions I))
 (CB:derives G (Le (ArithmeticIdentityReplaceSetup.syntax_bound I) (ArithmeticHereditaryNormalSetup.syntax_bound (source P))))
 (CW:derives G (Le (ArithmeticSingleEnvironmentBounds.limit (ArithmeticIdentityReplaceSetup.syntax_bound I)) (ArithmeticHereditaryNormalSetup.worker_bound (source P))))
 (HF:derives G (fact (ArithmeticIdentityReplaceSetup.source_table I) (Succ (ArithmeticIdentityReplaceSetup.syntax_bound I)) (ArithmeticHereditaryProgram.slot op) xs)) :
 derives G (fact (ArithmeticHereditaryNormalSetup.worker_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.worker_bound (source P))) (ArithmeticHereditaryProgram.slot op) xs).
Proof.
 eapply ArithmeticHereditaryCarrier.two_model_fact;
 [eapply transitive;[apply ArithmeticSingleEnvironmentBounds.source_capacity|exact CW]|exact CB|
  exact (ArithmeticIdentityReplaceSetup.original_model G I MI)|
  exact (ArithmeticHereditaryNormalSetup.original_model G (source P) (source_conditions G P MP))|
  exact (ArithmeticIdentityReplaceSetup.source_model G I MI)|
  exact (ArithmeticHereditaryNormalSetup.worker_model G (source P) (source_conditions G P MP))|exact HF].
Defined.
Definition construct G P I n E u
 (MP:derives G (conditions P)) (MI:derives G (ArithmeticIdentityReplaceSetup.conditions I))
 (CB:derives G (Le (ArithmeticIdentityReplaceSetup.syntax_bound I) (ArithmeticHereditaryNormalSetup.syntax_bound (source P))))
 (CW:derives G (Le (ArithmeticSingleEnvironmentBounds.limit (ArithmeticIdentityReplaceSetup.syntax_bound I)) (ArithmeticHereditaryNormalSetup.worker_bound (source P))))
 (BN:derives G (Le n (ArithmeticIdentityReplaceSetup.normal_bound I)))
 (HI:derives G (ArithmeticIdentityReplaceSyntax.identity I n E))
 (HU:derives G (fact (ArithmeticIdentityReplaceSetup.syntax_table I) (Succ (ArithmeticIdentityReplaceSetup.syntax_bound I)) Scope [n;u])) :
 derives G (And
  (fact (ArithmeticHereditaryNormalSetup.worker_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.worker_bound (source P))) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Push) [Zero;n;u;binary GExtend E u])
  (And (ArithmeticTypedEnvironmentSyntax.scoped (source P) n (Succ n) (binary GExtend E u))
       (ArithmeticWorkerConstructionSyntax.rooted P n (binary GExtend E u)))).
Proof.
 pose proof (reflects G _ _ (field_bound G _ _ Scope [n;u] 0 HU)) as HN.
 pose proof (reflects G _ _ (field_bound G _ _ Scope [n;u] 1 HU)) as HUb.
 pose proof (ArithmeticIdentityReplaceOperations.identity_code G I n E HI) as HEb.
 pose proof (source_fact G P I ArithmeticHereditaryProgram.Identity [n;E] MP MI CB CW HI) as PI.
 pose proof (source_fact G P I ArithmeticHereditaryProgram.EnvScope [n;n;E] MP MI CB CW
  (ArithmeticIdentityReplaceOperations.scoped_identity G I n E MI BN HI)) as PS.
 pose proof (ArithmeticModelCarrier.original_fact G _ _ _ _ Scope [n;u] CB
  (ArithmeticIdentityReplaceSetup.original_model G I MI)
  (ArithmeticHereditaryNormalSetup.original_model G (source P) (source_conditions G P MP)) HU) as PU.
 assert (HF:derives G (ArithmeticTypedEnvironmentSyntax.scoped (source P) n (Succ n) (binary GExtend E u))).
 { eapply ArithmeticHereditaryConstructors.scope_extension;
   [exact (ArithmeticHereditaryNormalSetup.worker_model G (source P) (source_conditions G P MP))|exact PS|exact PU|].
   exact (ArithmeticSingleEnvironmentBounds.scope_bound G _ _ n u E HN HUb HEb CW). }
 apply and_intro.
 - eapply ArithmeticHereditaryConstructors.push_zero;
   [exact (ArithmeticHereditaryNormalSetup.worker_model G (source P) (source_conditions G P MP))|exact PI|].
   exact (ArithmeticSingleEnvironmentBounds.push_bound G _ _ n u E HN HUb HEb CW).
 - apply and_intro;[exact HF|exact (ArithmeticTypedEnvironmentRoots.seed G P n (Succ n) (binary GExtend E u) MP HF)].
Defined.
End ArithmeticTypedSingleRoot.
Print Assumptions ArithmeticTypedSingleRoot.construct.
