(** Recover the small Shift needed for cancellation from lookup-type normality.
    The observation may be in the final source model; its output is bounded
    by the earlier worker root model using actual Shift functionality. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNaturalitySetup ArithmeticIteratedEnvironmentSetup
 ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax ArithmeticSingleEnvironmentBounds
 ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionOperations
 ArithmeticShiftModelRecovery.
Module ArithmeticTypedSingleInput.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax.ArithmeticWorkerConstructionSyntax.
Definition normal_export G P I n A
 (MP:derives G (conditions P)) (MI:derives G (ArithmeticIdentityReplaceSetup.conditions I))
 (CB:derives G (Le (ArithmeticIdentityReplaceSetup.syntax_bound I) (ArithmeticHereditaryNormalSetup.syntax_bound (source P))))
 (CN:derives G (Le (ArithmeticIdentityReplaceSetup.normal_bound I) (ArithmeticHereditaryNormalSetup.normal_bound (source P))))
 (NA:derives G (ArithmeticIdentityReplaceSyntax.normal true I n A)) :
 derives G (ArithmeticHereditaryNormalSyntax.normal (source P) n A).
Proof.
 exact (ArithmeticRelativeModelCarrier.two_model_fact G _ _ _ _ _ _ _ _ ArithmeticNormalizedProgram.Normal [n;A]
  CN CB (ArithmeticIdentityReplaceSetup.original_model G I MI)
  (ArithmeticHereditaryNormalSetup.original_model G (source P) (source_conditions G P MP))
  (ArithmeticIdentityReplaceSetup.normal_model G I MI)
  (ArithmeticHereditaryNormalSetup.normal_model G (source P) (source_conditions G P MP)) NA).
Defined.
Definition root_range G P (MP:derives G (conditions P)) :
 derives G (Le (ArithmeticIteratedEnvironmentSetup.base_bound (lifts P)) (range_bound P)).
Proof.
 eapply transitive;[|exact (root_worker_cover G P MP)].
 eapply transitive;[apply ArithmeticSingleEnvironmentBounds.source_capacity|exact (root_construction_cover G P MP)].
Defined.
Definition from_normal G P J n A B
 (MP:derives G (conditions P)) (MJ:derives G (ArithmeticHereditaryNormalSetup.conditions J))
 (CJ:derives G (Le (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P)) (ArithmeticHereditaryNormalSetup.syntax_bound J)))
 (NA:derives G (ArithmeticHereditaryNormalSyntax.normal (source P) n A))
 (HS:derives G (fact (ArithmeticHereditaryNormalSetup.syntax_table J) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound J)) Shift [Zero;A;B])) :
 derives G (And (Le B (range_bound P)) (shifted P Zero A B)).
Proof.
 assert (HR:derives G (fact (ArithmeticIteratedEnvironmentSetup.base_table (lifts P))
  (Succ (ArithmeticIteratedEnvironmentSetup.base_bound (lifts P))) Shift [Zero;A;B])).
 { eapply ArithmeticShiftModelRecovery.recover;
   [exact (scope_model G P MP)|exact (ArithmeticWorkerConstructionOperations.root_original_model G P MP)|
    exact (ArithmeticHereditaryNormalSetup.original_model G J MJ)|exact (root_shift_cover G P MP)|
    eapply transitive;[exact (ArithmeticWorkerConstructionOperations.root_completion_include G P MP)|exact CJ]|
    apply zero|exact (ArithmeticWorkerConstructionOperations.source_normal_scope G P n A MP NA)|exact HS]. }
 apply and_intro.
 - eapply transitive;[apply reflects;exact (field_bound G _ _ Shift [Zero;A;B] 2 HR)|exact (root_range G P MP)].
 - eapply ArithmeticModelCarrier.original_fact;
   [exact (ArithmeticWorkerConstructionOperations.root_completion_include G P MP)|
    exact (ArithmeticWorkerConstructionOperations.root_original_model G P MP)|
    exact (ArithmeticHereditaryNaturalitySetup.completion_model G (transport P) (transport_conditions G P MP))|exact HR].
Defined.
Definition construct G P I J n A B
 (MP:derives G (conditions P)) (MI:derives G (ArithmeticIdentityReplaceSetup.conditions I))
 (MJ:derives G (ArithmeticHereditaryNormalSetup.conditions J))
 (CB:derives G (Le (ArithmeticIdentityReplaceSetup.syntax_bound I) (ArithmeticHereditaryNormalSetup.syntax_bound (source P))))
 (CN:derives G (Le (ArithmeticIdentityReplaceSetup.normal_bound I) (ArithmeticHereditaryNormalSetup.normal_bound (source P))))
 (CJ:derives G (Le (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P)) (ArithmeticHereditaryNormalSetup.syntax_bound J)))
 (NA:derives G (ArithmeticIdentityReplaceSyntax.normal true I n A))
 (HS:derives G (fact (ArithmeticHereditaryNormalSetup.syntax_table J) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound J)) Shift [Zero;A;B])) :
 derives G (And (Le B (range_bound P)) (shifted P Zero A B)).
Proof. eapply from_normal;[exact MP|exact MJ|exact CJ|exact (normal_export G P I n A MP MI CB CN NA)|exact HS]. Defined.
End ArithmeticTypedSingleInput.
Print Assumptions ArithmeticTypedSingleInput.construct.
