(** Identity cancellation constructs the replacement in a typed single entry.
    Target typing is retained at the original, unshifted lookup type. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryProgram ArithmeticHereditaryCarrier ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNaturalitySetup ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax
 ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedEnvironment ArithmeticInputReplacementCancellation.
Module ArithmeticTypedSingleReplacement.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup
 ArithmeticWorkerConstructionSyntax.ArithmeticWorkerConstructionSyntax.
Definition export G P K op xs
 (MP:derives G (conditions P)) (MK:derives G (ArithmeticHereditaryNormalSetup.conditions K))
 (CB:derives G (Le (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P)) (ArithmeticHereditaryNormalSetup.syntax_bound K)))
 (CW:derives G (Le (destination_bound P) (ArithmeticHereditaryNormalSetup.worker_bound K)))
 (HF:derives G (fact (destination_table P) (Succ (destination_bound P)) (ArithmeticHereditaryProgram.slot op) xs)) :
 derives G (fact (ArithmeticHereditaryNormalSetup.worker_table K) (Succ (ArithmeticHereditaryNormalSetup.worker_bound K)) (ArithmeticHereditaryProgram.slot op) xs).
Proof.
 exact (ArithmeticHereditaryCarrier.two_model_fact G _ _ _ _ _ _ _ _ op xs CW CB
  (ArithmeticHereditaryNaturalitySetup.completion_model G (transport P) (transport_conditions G P MP))
  (ArithmeticHereditaryNormalSetup.original_model G K MK) (destination_model G P MP)
  (ArithmeticHereditaryNormalSetup.worker_model G K MK) HF).
Defined.
Definition construct G P I K r n D E A u v B
 (MP:derives G (conditions P)) (MI:derives G (ArithmeticIdentityReplaceSetup.conditions I))
 (MK:derives G (ArithmeticHereditaryNormalSetup.conditions K))
 (CI:derives G (Le (ArithmeticIdentityReplaceSetup.syntax_bound I) (ArithmeticHereditaryNormalSetup.syntax_bound (source P))))
 (WI:derives G (Le (ArithmeticIdentityReplaceSetup.worker_bound I) (worker_bound P)))
 (CB:derives G (Le (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P)) (ArithmeticHereditaryNormalSetup.syntax_bound K)))
 (CW:derives G (Le (destination_bound P) (ArithmeticHereditaryNormalSetup.worker_bound K)))
 (BR:derives G (Le r (ArithmeticIdentityReplaceSetup.syntax_bound I)))
 (NA:derives G (ArithmeticIdentityReplaceSyntax.normal true I n A))
 (HI:derives G (ArithmeticIdentityReplaceSyntax.identity I n E))
 (HR:derives G (rooted P n (binary GExtend E u)))
 (HS:derives G (shifted P Zero A B)) (BB:derives G (Le B (range_bound P)))
 (HT:derives G (ArithmeticTypedEnvironmentSyntax.typing K n D v A)) :
 derives G (ArithmeticTypedEnvironmentSyntax.replacement K r n D (binary GExtend E u) B v).
Proof.
 eapply ArithmeticTypedEnvironment.replacement_intro;[|exact HT].
 apply (export G P K ArithmeticHereditaryProgram.Replace [r;n;binary GExtend E u;B;A] MP MK CB CW).
 exact (ArithmeticInputReplacementCancellation.with_identity G P I r n E A u B MP MI CI WI BR NA HI HR HS BB).
Defined.
End ArithmeticTypedSingleReplacement.
Print Assumptions ArithmeticTypedSingleReplacement.construct.
