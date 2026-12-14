(** Inclusion of the actual normal-entry graph follows from nested least
    model inclusion. No entry-wise completeness or normality is assumed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticNormalizedProgram ArithmeticRelativeModelCarrier ArithmeticPositiveClosureSyntax ArithmeticPositiveMonotonicity ArithmeticMembershipInterpretation ArithmeticEnvironmentInvariantProgram ArithmeticHereditaryProgram ArithmeticHereditaryCarrier ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.
Module ArithmeticTypedDestinationCarriers.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticPositiveMonotonicity.ArithmeticPositiveMonotonicity ArithmeticMembershipInterpretation.ArithmeticMembershipInterpretation ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Definition normal_included G P J (MP:derives G (conditions P)) (MJ:derives G (conditions J))
 (CB:derives G (Le (syntax_bound P) (syntax_bound J))) (CN:derives G (Le (normal_bound P) (normal_bound J))) :
 derives G (included (normal_table P) (normal_table J) (Succ (normal_bound P))).
Proof.
 exact (ArithmeticRelativeModelCarrier.included_models G ArithmeticNormalizedProgram.program
 (normal_bound P) (normal_bound J) (syntax_table P) (Succ (syntax_bound P)) (syntax_table J) (Succ (syntax_bound J))
 (normal_table P) (normal_table J) CN (successor_monotone G _ _ CB)
 (ArithmeticModelCarrier.original_included G _ _ _ _ CB (original_model G P MP) (original_model G J MJ))
 (normal_model G P MP) (normal_model G J MJ)).
Defined.
Definition entry_included G P J (MP:derives G (conditions P)) (MJ:derives G (conditions J))
 (CB:derives G (Le (syntax_bound P) (syntax_bound J))) (CN:derives G (Le (normal_bound P) (normal_bound J)))
 (CE:derives G (Le (entry_bound P) (entry_bound J))) :
 derives G (included (entry_table P) (entry_table J) (Succ (entry_bound P))).
Proof.
 exact (ArithmeticRelativeModelCarrier.included_models G (ArithmeticEnvironmentInvariantProgram.program Lookup)
 (entry_bound P) (entry_bound J) (normal_table P) (Succ (normal_bound P)) (normal_table J) (Succ (normal_bound J))
 (entry_table P) (entry_table J) CE (successor_monotone G _ _ CN)
 (normal_included G P J MP MJ CB CN) (entry_model G P MP) (entry_model G J MJ)).
Defined.
Definition normal_environment G P J n E (MP:derives G (conditions P)) (MJ:derives G (conditions J))
 (CB:derives G (Le (syntax_bound P) (syntax_bound J))) (CN:derives G (Le (normal_bound P) (normal_bound J)))
 (CE:derives G (Le (entry_bound P) (entry_bound J)))
 (HE:derives G (ArithmeticHereditaryNormalSyntax.environment P n E)) :
 derives G (ArithmeticHereditaryNormalSyntax.environment J n E).
Proof.
 apply and_intro;[eapply transitive;[eapply and_left;exact HE|apply successor_monotone;exact CE]|].
 eapply use_included;[exact (entry_included G P J MP MJ CB CN CE)|eapply and_left;exact HE|eapply and_right;exact HE].
Defined.
Definition worker G P J op xs (MP:derives G (conditions P)) (MJ:derives G (conditions J))
 (CB:derives G (Le (syntax_bound P) (syntax_bound J))) (CW:derives G (Le (worker_bound P) (worker_bound J)))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (ArithmeticHereditaryProgram.slot op) xs)) :
 derives G (fact (worker_table J) (Succ (worker_bound J)) (ArithmeticHereditaryProgram.slot op) xs).
Proof. exact (ArithmeticHereditaryCarrier.two_model_fact G (worker_bound P) (worker_bound J) (syntax_bound P) (syntax_bound J)
 (syntax_table P) (syntax_table J) (worker_table P) (worker_table J) op xs CW CB
 (original_model G P MP) (original_model G J MJ) (worker_model G P MP) (worker_model G J MJ) HF). Defined.
End ArithmeticTypedDestinationCarriers.
Print Assumptions ArithmeticTypedDestinationCarriers.normal_environment.
Print Assumptions ArithmeticTypedDestinationCarriers.worker.
