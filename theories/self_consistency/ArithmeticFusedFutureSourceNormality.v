(** Use the original typing table for the induction and its fixed reserve
    for physical source typing and classifier normality. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticModelCarrier ArithmeticTypingOffsetSetup
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureSourceReserve ArithmeticFusedFutureBinderChoice.
Module ArithmeticFusedFutureSourceNormality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation C s:=(ArithmeticFusedFutureBinderChoice.source (origin s)).
Definition models G s v (h:derives G (start s v)):
 derives G (ArithmeticFusedFutureSourceReserve.models (origin s) (src_graph s) (src_normal s)).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ h)) as hi.
 apply and_intro;[exact (ArithmeticTypingOffsetSetup.source_original _ (independent s) hi)|
 exact (ArithmeticTypingOffsetSetup.source_auxiliary _ (independent s) hi)].
Defined.
Definition original G s v op xs (mo:derives G (conditions (origin s))) (h:derives G (start s v))
 (f:derives G (ArithmeticNormalizedFacts.fact (normal_table (origin s)) (Succ (normal_bound (origin s))) op xs)):
 derives G (ArithmeticNormalizedFacts.fact (src_normal s) (Succ (C s)) op xs).
Proof. exact (ArithmeticFusedFutureSourceReserve.original _ _ _ _ _ _ mo (models _ _ _ h) f). Defined.
Definition classifier G s v k D t A (mo:derives G (conditions (origin s))) (h:derives G (start s v))
 (ty:derives G (ArithmeticTypedEnvironmentSyntax.typing (origin s) k D t A)):
 derives G (ArithmeticNormalizedFacts.fact (src_normal s) (Succ (C s)) ArithmeticNormalizedProgram.Normal [k;A]).
Proof. exact (ArithmeticFusedFutureSourceReserve.type_normal _ _ _ _ _ _ _ _ mo (models _ _ _ h) ty). Defined.
Definition numeral G s v a i (mo:derives G (conditions (origin s))) (h:derives G (start s v))
 (f:derives G (ArithmeticCheckerFacts.fact (syntax_table (origin s)) (Succ (syntax_bound (origin s))) ArithmeticCheckerProgram.Natural [a;i])):
 derives G (ArithmeticCheckerFacts.fact (src_graph s) (Succ (C s)) ArithmeticCheckerProgram.Natural [a;i]).
Proof. eapply ArithmeticModelCarrier.original_fact;
 [apply ArithmeticFusedFutureSourceReserve.syntax|exact (original_model _ _ mo)|
 exact (and_left _ _ _ (models _ _ _ h))|exact f]. Defined.
End ArithmeticFusedFutureSourceNormality.
Print Assumptions ArithmeticFusedFutureSourceNormality.original.
Print Assumptions ArithmeticFusedFutureSourceNormality.classifier.
Print Assumptions ArithmeticFusedFutureSourceNormality.numeral.
