(** A constructed binder step: both prefixes and bounded next models with
    complete environment support. Declaration typing is a recursive premise;
    the next prefixes, models, scope and normality are conclusions. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticCallBounds ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetCarrier
 ArithmeticSupportedEnvironmentSyntax ArithmeticJointWorkerReserve ArithmeticSupportedLiftNumerics ArithmeticSupportedLiftReserve
 ArithmeticSupportedLiftNumericConstruction ArithmeticJointWorkerState ArithmeticJointWorkerStorage ArithmeticSupportedLiftUniformResult
 ArithmeticBinderPrefixes ArithmeticBinderPrefixesConstruction ArithmeticSupportedPrefixCapacity.
Module ArithmeticJointBinderStep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticCallBounds.ArithmeticCallBounds ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Section Mode.
Variable retained:bool.
Section CoveredStep.
Context (G:list formula) (N:ArithmeticHereditaryNormalSetup.parameters) (B b i h L C:term) (P Q:ArithmeticTypingOffsetParameters.parameters).
Let V:=ArithmeticJointWorkerReserve.helper_limit B b h h.
Let D:=ArithmeticJointWorkerReserve.data_limit b h.
Context (S:ArithmeticHereditaryNormalSetup.parameters) (Lo r m Cb n Db d k E l F A T Z a av:term)
 (HB:derives G (Le (numeral 5) b)) (HI:derives G (Le (Succ i) h))
 (HC:derives G (ArithmeticJointWorkerState.state N B b h i L C))
 (MN:derives G (ArithmeticHereditaryNormalSetup.conditions N))
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions Q))
 (CP:derives G (ArithmeticSupportedPrefixCapacity.capacity P h V D))
 (CQ:derives G (ArithmeticSupportedPrefixCapacity.capacity Q h V D))
 (DI:derives G (Le d i)) (EC:derives G (Le E C)) (FC:derives G (Le F C))
 (CB:derives G (Le (ArithmeticTypingOffsetParameters.src_bound P) B))
 (WP:derives G (fact (ArithmeticTypingOffsetParameters.src_aux P) (Succ (ArithmeticTypingOffsetParameters.src_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [m;Cb]))
 (WQ:derives G (fact (ArithmeticTypingOffsetParameters.src_aux Q) (Succ (ArithmeticTypingOffsetParameters.src_bound Q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [n;Db]))
 (HP:derives G (ArithmeticBinderPrefixes.state P Q m Cb n Db d k E l F))
 (TA:derives G (fact (ArithmeticTypingOffsetParameters.src_aux P) (Succ (ArithmeticTypingOffsetParameters.src_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [k;E;A;unary TSort a]))
 (NA:derives G (fact (ArithmeticTypingOffsetParameters.src_aux P) (Succ (ArithmeticTypingOffsetParameters.src_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [k;A]))
 (NV:derives G (fact (ArithmeticTypingOffsetParameters.src_original P) (Succ (ArithmeticTypingOffsetParameters.src_bound P)) Natural [a;av]))
 (TT:derives G (fact (ArithmeticTypingOffsetParameters.out_aux Q)
 (Succ (ArithmeticTypingOffsetParameters.out_aux_bound Q))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [l;F;T;unary TSort a]))
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced N r l Z A T))
 (MS:derives G (model (ArithmeticHereditaryNormalSetup.syntax_bound S)
 (ArithmeticHereditaryNormalSetup.syntax_table S) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound S))))
 (HE:derives G ((ArithmeticSupportedEnvironmentSyntax.environment_for retained) S P Q N Lo r m Cb n Db d k E l F Z)).
Definition construct_covered_for (SQ:derives G (fact (ArithmeticTypingOffsetParameters.scope_table Q)
 (Succ (ArithmeticTypingOffsetParameters.scope_bound Q)) Context [n;Db])) : derives G (And
 (ArithmeticBinderPrefixes.state P Q m Cb n Db (Succ d) (Succ k) (binary GExtend E A) (Succ l) (binary GExtend F T))
 ((ArithmeticSupportedLiftUniformResult.package_for retained) (ArithmeticJointWorkerStorage.reserved B b h) S P Q N L C r m Cb n Db d k E l F A T Z)).
Proof.
 pose proof (and_left _ _ _ HC) as HL.
 pose proof (ArithmeticJointWorkerState.logarithm G N B b h i L C HC) as HS.
 pose proof (ArithmeticJointWorkerState.worker G N B b h i L C HC) as HN.
 pose proof (ArithmeticJointWorkerState.context G N B b h i L C HC) as HF.
 pose proof (ArithmeticJointWorkerState.helpers G N B b h i L C HC) as HH.
 pose proof (ArithmeticJointWorkerReserve.update_limit G N b i h L C HB HL HI HS HN HF) as UD.
 pose proof (ArithmeticSupportedLiftReserve.helper_monotone G B b h i h (forget_successor G i h HI)) as HV.
 assert (DH:derives G (Le (Succ d) h)) by (eapply transitive;[apply successor_monotone;exact DI|exact HI]).
 apply and_intro.
 - eapply (ArithmeticBinderPrefixesConstruction.construct_covered G N L C P Q h V D m Cb n Db d k E l F r Z A T a av);
   [exact MN|exact MP|exact MQ|exact CP|exact CQ|exact DH|exact EC|exact FC|exact UD| | | |exact WP|exact HP|exact TA|exact NA|exact NV|exact TT|exact HW| |exact SQ].
   + eapply transitive;[eapply and_left;exact HH|exact HV].
   + eapply transitive;[eapply and_left;eapply and_right;exact HH|exact HV].
   + eapply transitive;[exact CB|apply extend_right].
   + eapply and_left;eapply and_right;exact HE.
 - eapply ((ArithmeticSupportedLiftUniformResult.uniform_for retained) G B b i h S P Q N L C r m Cb n Db d k E l F A T Z);
   [exact HB|exact HL|exact HI|exact HS|exact HN|exact HF|exact HH|].
   eapply ((ArithmeticSupportedLiftNumericConstruction.covered_for retained) G N B b i h L C HB HL HI HS HN HF HH P Q CP CQ S Lo r m Cb n Db d k E l F A T Z);
   [exact MN|exact MP|exact MQ|exact DI|exact FC| |exact HW|exact MS|exact HE].
   do 3 eapply and_right;exact HP.
Defined.
End CoveredStep.

Section ReservedStep.
Context (G:list formula) (N:ArithmeticHereditaryNormalSetup.parameters) (B b i h L C Cs Rs Ns Ct Rt Nt:term)
 (p q:nat->term).
Let V:=ArithmeticJointWorkerReserve.helper_limit B b h h.
Let D:=ArithmeticJointWorkerReserve.data_limit b h.
Let P:=ArithmeticSupportedLiftNumerics.selected Cs Rs Ns h V D p.
Let Q:=ArithmeticSupportedLiftNumerics.selected Ct Rt Nt h V D q.
Context (S:ArithmeticHereditaryNormalSetup.parameters) (Lo r m Cb n Db d k E l F A T Z a av:term)
 (HB:derives G (Le (numeral 5) b)) (HI:derives G (Le (Succ i) h))
 (HC:derives G (ArithmeticJointWorkerState.state N B b h i L C))
 (MN:derives G (ArithmeticHereditaryNormalSetup.conditions N))
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions Q))
 (DI:derives G (Le d i)) (EC:derives G (Le E C)) (FC:derives G (Le F C))
 (CB:derives G (Le Cs B))
 (WP:derives G (fact Ns (Succ Cs) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [m;Cb]))
 (WQ:derives G (fact Nt (Succ Ct) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [n;Db]))
 (HP:derives G (ArithmeticBinderPrefixes.state P Q m Cb n Db d k E l F))
 (TA:derives G (fact Ns (Succ Cs) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [k;E;A;unary TSort a]))
 (NA:derives G (fact Ns (Succ Cs) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [k;A]))
 (NV:derives G (fact Rs (Succ Cs) Natural [a;av]))
 (TT:derives G (fact (ArithmeticTypingOffsetParameters.out_aux Q)
 (Succ (ArithmeticTypingOffsetParameters.out_aux_bound Q))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [l;F;T;unary TSort a]))
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced N r l Z A T))
 (MS:derives G (model (ArithmeticHereditaryNormalSetup.syntax_bound S)
 (ArithmeticHereditaryNormalSetup.syntax_table S) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound S))))
 (HE:derives G ((ArithmeticSupportedEnvironmentSyntax.environment_for retained) S P Q N Lo r m Cb n Db d k E l F Z)).
Definition construct_scoped_for (SQ:derives G (fact (ArithmeticTypingOffsetParameters.scope_table Q)
 (Succ (ArithmeticTypingOffsetParameters.scope_bound Q)) Context [n;Db])) : derives G (And
 (ArithmeticBinderPrefixes.state P Q m Cb n Db (Succ d) (Succ k) (binary GExtend E A) (Succ l) (binary GExtend F T))
 ((ArithmeticSupportedLiftUniformResult.package_for retained) (ArithmeticJointWorkerStorage.reserved B b h) S P Q N L C r m Cb n Db d k E l F A T Z)).
Proof.
 exact (construct_covered_for G N B b i h L C P Q S Lo r m Cb n Db d k E l F A T Z a av
 HB HI HC MN MP MQ (ArithmeticSupportedPrefixCapacity.selected _ Cs Rs Ns h V D p)
 (ArithmeticSupportedPrefixCapacity.selected _ Ct Rt Nt h V D q)
 DI EC FC CB WP HP TA NA NV TT HW MS HE SQ).
Defined.
Definition construct_for : derives G (And
 (ArithmeticBinderPrefixes.state P Q m Cb n Db (Succ d) (Succ k) (binary GExtend E A) (Succ l) (binary GExtend F T))
 ((ArithmeticSupportedLiftUniformResult.package_for retained) (ArithmeticJointWorkerStorage.reserved B b h) S P Q N L C r m Cb n Db d k E l F A T Z)).
Proof. exact (construct_scoped_for (ArithmeticTypingOffsetCarrier.wf_scope G Q n Db MQ WQ)). Defined.
End ReservedStep.
End Mode.
Definition construct := construct_for false.
Definition construct_scoped := construct_scoped_for false.
End ArithmeticJointBinderStep.
Print Assumptions ArithmeticJointBinderStep.construct.
Print Assumptions ArithmeticJointBinderStep.construct_scoped_for.

Print Assumptions ArithmeticJointBinderStep.construct_covered_for.
