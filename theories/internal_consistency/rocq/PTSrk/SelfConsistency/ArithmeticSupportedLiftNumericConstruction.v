(** Construct the bounded next models and full lift using the uniform joint
    resource reserve. Data and helper guards are deductions, not premises. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticTreeCodes ArithmeticPairEnvelope
 ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticTypingOffsetSetup ArithmeticTypedOffsetPrefix ArithmeticSupportedEnvironmentSyntax
 ArithmeticJointWorkerData ArithmeticJointWorkerDataGuards ArithmeticJointWorkerIteration ArithmeticJointWorkerReserve
 ArithmeticSupportedLiftNumerics ArithmeticSupportedLiftReserve ArithmeticSupportedLiftModelResult ArithmeticSupportedLiftModelConstruction ArithmeticSupportedPrefixCapacity ArithmeticTypingOffsetParameters.
Module ArithmeticSupportedLiftNumericConstruction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticSupportedLiftNumerics.ArithmeticSupportedLiftNumerics.
Section Mode.
Variable retained:bool.
Section NumericInvariant.
Context (G:list formula) (N:ArithmeticHereditaryNormalSetup.parameters) (B b i h L C:term).
Context (HB:derives G (Le (numeral 5) b)) (HL:derives G (Le (numeral 5) L))
 (HI:derives G (Le (Succ i) h))
 (HS:derives G (envelope (ArithmeticJointWorkerIteration.budget b i) L))
 (HN:derives G (envelope L (ArithmeticHereditaryNormalSetup.worker_bound N)))
 (HC:derives G (envelope L C))
 (HH:derives G (ArithmeticJointWorkerReserve.helpers B b h i N)).
Let D:=ArithmeticJointWorkerReserve.data_limit b h.
Let V:=ArithmeticJointWorkerReserve.helper_limit B b h h.
Context (Cs Rs Ns Ct Rt Nt:term) (p q:nat->term).
Let P:=selected Cs Rs Ns h V D p.
Let Q:=selected Ct Rt Nt h V D q.
Definition covered_for (P0 Q0:ArithmeticTypingOffsetParameters.parameters)
 (CP:derives G (ArithmeticSupportedPrefixCapacity.capacity P0 h V D))
 (CQ:derives G (ArithmeticSupportedPrefixCapacity.capacity Q0 h V D)) S Lo r m Cb n Db d k E l F A T Z
 (MN:derives G (ArithmeticHereditaryNormalSetup.conditions N))
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions P0))
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions Q0))
 (DI:derives G (Le d i)) (FC:derives G (Le F C))
 (PF:derives G (ArithmeticTypedOffsetPrefix.state Q0 n Db d F))
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced N r l Z A T))
 (MS:derives G (ArithmeticCheckerFacts.model (ArithmeticHereditaryNormalSetup.syntax_bound S)
 (ArithmeticHereditaryNormalSetup.syntax_table S) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound S))))
 (HE:derives G ((ArithmeticSupportedEnvironmentSyntax.environment_for retained) S P0 Q0 N Lo r m Cb n Db d k E l F Z)) :
 derives G ((ArithmeticSupportedLiftModelResult.package_for retained) S P0 Q0 N L C r m Cb n Db d k E l F A T Z).
Proof.
 pose proof (ArithmeticJointWorkerReserve.update_limit G N b i h L C HB HL HI HS HN HC) as UD.
 eapply ((ArithmeticSupportedLiftModelConstruction.covered_for retained) G N L C P0 Q0 h V D S Lo r m Cb n Db d k E l F A T Z);
 [exact MN|exact HN|exact MP|exact MQ|exact CP|exact CQ| | |exact UD| |exact PF|exact HW|exact MS|exact HE].
 - exact (ArithmeticSupportedLiftReserve.completion_bound G N B b i h L C HB HL HI HS HN HC HH).
 - eapply transitive;[apply successor_monotone;exact DI|exact HI].
 - eapply transitive;[exact FC|].
   eapply transitive;[exact (ArithmeticJointWorkerDataGuards.input G N L C)|exact UD].
Defined.

Definition construct_for S Lo r m Cb n Db d k E l F A T Z
 (MN:derives G (ArithmeticHereditaryNormalSetup.conditions N))
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions Q))
 (DI:derives G (Le d i)) (FC:derives G (Le F C))
 (PF:derives G (ArithmeticTypedOffsetPrefix.state Q n Db d F))
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced N r l Z A T))
 (MS:derives G (ArithmeticCheckerFacts.model (ArithmeticHereditaryNormalSetup.syntax_bound S)
 (ArithmeticHereditaryNormalSetup.syntax_table S) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound S))))
 (HE:derives G ((ArithmeticSupportedEnvironmentSyntax.environment_for retained) S P Q N Lo r m Cb n Db d k E l F Z)) :
 derives G ((ArithmeticSupportedLiftModelResult.package_for retained) S P Q N L C r m Cb n Db d k E l F A T Z).
Proof. exact (covered_for P Q
 (ArithmeticSupportedPrefixCapacity.selected _ Cs Rs Ns h V D p)
 (ArithmeticSupportedPrefixCapacity.selected _ Ct Rt Nt h V D q)
 S Lo r m Cb n Db d k E l F A T Z MN MP MQ DI FC PF HW MS HE). Defined.
End NumericInvariant.
End Mode.
Definition construct := construct_for false.
End ArithmeticSupportedLiftNumericConstruction.
Print Assumptions ArithmeticSupportedLiftNumericConstruction.construct.

Print Assumptions ArithmeticSupportedLiftNumericConstruction.covered_for.
