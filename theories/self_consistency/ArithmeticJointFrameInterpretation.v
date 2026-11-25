(** Interpret a complete supported environment using the actual numerical
    state. Prefix depth, context seeds and typing capacity are derived here;
    the observing models and their inclusions remain explicit. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerFacts ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters
 ArithmeticTypingOffsetSetup ArithmeticFixedOriginInterpretation ArithmeticBinderPrefixes
 ArithmeticJointWorkerReserve ArithmeticJointWorkerState ArithmeticJointFrameSyntax
 ArithmeticSupportedLiftNumerics ArithmeticSupportedEnvironmentSyntax
 ArithmeticSupportedEnvironmentFrame ArithmeticSupportedEnvironmentInterpretation ArithmeticJointEnvironment.
Module ArithmeticJointFrameInterpretation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Section ReservedFrame.
Variables (G:list formula) (S J N:ArithmeticHereditaryNormalSetup.parameters)
 (B b h i L C Cs Rs Ns Ct Rt Nt:term) (p q:nat->term)
 (m Cb n Db d k E l F Lo r Z:term).
Let V:=ArithmeticJointWorkerReserve.helper_limit B b h h.
Let D:=ArithmeticJointWorkerReserve.data_limit b h.
Let P:=ArithmeticSupportedLiftNumerics.selected Cs Rs Ns h V D p.
Let Q:=ArithmeticSupportedLiftNumerics.selected Ct Rt Nt h V D q.
Hypothesis HF:derives G (ArithmeticJointFrameSyntax.frame P Q N B b h i L C m Cb n Db d k E l F).
Hypothesis MS:derives G (ArithmeticHereditaryNormalSetup.conditions S).
Hypothesis MJ:derives G (ArithmeticHereditaryNormalSetup.conditions J).
Hypothesis MP:derives G (ArithmeticTypingOffsetSetup.conditions P).
Hypothesis MQ:derives G (ArithmeticTypingOffsetSetup.conditions Q).
Hypothesis PS:derives G (Le (ArithmeticTypingOffsetParameters.out_bound P) (ArithmeticHereditaryNormalSetup.syntax_bound S)).
Hypothesis PN:derives G (Le (ArithmeticTypingOffsetParameters.out_aux_bound P) (ArithmeticHereditaryNormalSetup.normal_bound S)).
Hypothesis QS:derives G (Le (ArithmeticTypingOffsetParameters.out_bound Q) (ArithmeticHereditaryNormalSetup.syntax_bound J)).
Hypothesis QN:derives G (Le (ArithmeticTypingOffsetParameters.out_aux_bound Q) (ArithmeticHereditaryNormalSetup.normal_bound J)).
Hypothesis LD:derives G (Le Lo D).
Hypothesis HE:derives G (ArithmeticSupportedEnvironmentSyntax.environment S P Q N Lo r m Cb n Db d k E l F Z).

Definition numerical : derives G (ArithmeticJointWorkerState.state N B b h i L C).
Proof. eapply and_left;exact HF. Defined.
Definition iteration : derives G (Le i h).
Proof. eapply and_left;eapply and_right;exact numerical. Defined.
Definition depth : derives G (Le d h).
Proof. eapply transitive;[eapply and_left;eapply and_right;exact HF|exact iteration]. Defined.
Definition worker : derives G (Le (ArithmeticHereditaryNormalSetup.worker_bound N) D).
Proof. exact (ArithmeticJointWorkerReserve.field_limit G b i h L _ iteration
 (ArithmeticJointWorkerState.logarithm G N B b h i L C numerical)
 (ArithmeticJointWorkerState.worker G N B b h i L C numerical)). Defined.
Definition context : derives G (Le C D).
Proof. exact (ArithmeticJointWorkerReserve.field_limit G b i h L C iteration
 (ArithmeticJointWorkerState.logarithm G N B b h i L C numerical)
 (ArithmeticJointWorkerState.context G N B b h i L C numerical)). Defined.
Definition source_context : derives G (Le E D).
Proof. eapply transitive;[eapply and_left;do 2 eapply and_right;exact HF|exact context]. Defined.
Definition target_context : derives G (Le F D).
Proof. eapply transitive;[eapply and_left;do 3 eapply and_right;exact HF|exact context]. Defined.
Definition target_depth : derives G (Le l D).
Proof.
 eapply transitive;[|exact worker].
 apply ArithmeticDiscreteOrder.reflects.
 exact (ArithmeticCheckerFacts.field_bound G _ _
  (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [l;k;Z] 0 (and_left _ _ _ HE)).
Defined.
Definition prefixes : derives G (ArithmeticBinderPrefixes.state P Q m Cb n Db d k E l F).
Proof. do 4 eapply and_right;exact HF. Defined.
Definition frame : derives G (ArithmeticSupportedEnvironmentFrame.frame S P Q J Lo m Cb n Db d k E l F).
Proof.
 apply and_intro;[exact MS|apply and_intro;[exact MP|apply and_intro;[exact MQ|apply and_intro;[exact MJ|]]]].
 apply and_intro;[exact PS|apply and_intro;[exact PN|apply and_intro;[exact QS|apply and_intro;[exact QN|]]]].
 apply and_intro;[exact depth|apply and_intro;[exact depth|]].
 apply and_intro;[eapply and_left;exact prefixes|].
 apply and_intro;[eapply and_left;eapply and_right;exact prefixes|].
 apply and_intro;[eapply and_left;do 2 eapply and_right;exact prefixes|].
 apply and_intro;[do 3 eapply and_right;exact prefixes|].
 apply and_intro.
 - eapply transitive;[exact source_context|apply ArithmeticSupportedLiftNumerics.data_seed].
 - apply and_intro.
   + eapply transitive;[exact target_context|apply ArithmeticSupportedLiftNumerics.data_seed].
   + exact (ArithmeticSupportedLiftNumerics.typing_capacity G Ct Rt Nt h V D q l F Lo Lo MQ target_depth target_context LD LD).
Defined.
Definition environment : derives G (ArithmeticJointEnvironment.environment S N J Lo r k E l F Z).
Proof. exact (ArithmeticSupportedEnvironmentInterpretation.environment G S P Q N J Lo r m Cb n Db d k E l F Z frame HE). Defined.
End ReservedFrame.
End ArithmeticJointFrameInterpretation.
Print Assumptions ArithmeticJointFrameInterpretation.worker.
Print Assumptions ArithmeticJointFrameInterpretation.frame.
Print Assumptions ArithmeticJointFrameInterpretation.environment.
