(** Expansion preserves the worker count. Its literal new function wrapper
    and its certificate query bounds fit the original input-mass budget. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticCertificateMassProgram ArithmeticCertificateMassPositive ArithmeticReadbackMassDegree ArithmeticReadbackMassBudget
 ArithmeticReadbackMassCarrier ArithmeticReadbackMassConstructors ArithmeticReadbackMassQueries ArithmeticReadbackMassAssembly
 ArithmeticReadbackMassLinear.
Module ArithmeticReadbackMassExpansion.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticReadbackMassDegree.ArithmeticReadbackMassDegree
 ArithmeticReadbackMassBudget.ArithmeticReadbackMassBudget ArithmeticReadbackMassCarrier.ArithmeticReadbackMassCarrier
 ArithmeticReadbackMassQueries.ArithmeticReadbackMassQueries ArithmeticReadbackMassLinear.ArithmeticReadbackMassLinear.

Definition certificate d c:=binary CConversion (unary SAppLeft d) c.
Definition function G C B H R m T n f u d g c N p q
 (HM:derives G (ArithmeticCertificateMassProgram.model (carrier C) H))
 (MN:derives G (normal_model C B R m T))
 (HD:derives G (supported C B H T WeakTarget n f d g p))
 (HQ:derives G (supported C B H T ReadN n (binary TApp g u) c N q))
 (SU:derives G (ArithmeticCheckerFacts.fact R m Scope [n;u]))
 (HS:derives G (Le (function_mass p q) (mass_limit C)))
 (BN:derives G (Le n B)) (BF:derives G (Le (binary TApp f u) B))
 (BG:derives G (Le (binary TApp g u) B)) (BO:derives G (Le N B)) :
 derives G (supported C B H T ReadN n (binary TApp f u) (certificate d c) N (function_mass p q)).
Proof.
 assert (BW:derives G (Le (ArithmeticReadbackMassConstructors.unary_mass (Succ (atom SAppLeft)) p) (mass_limit C))).
 { eapply transitive;[apply ArithmeticReadbackMassConstructors.join_left|].
   eapply transitive;[apply ArithmeticReadbackMassConstructors.join_right|exact HS]. }
 assert (ZF:derives G (mass C H (atom SAppLeft) (Succ (atom SAppLeft)))).
 { apply ArithmeticReadbackMassConstructors.tag_fact;[exact HM|].
   eapply transitive;[apply ArithmeticReadbackMassConstructors.join_left|exact BW]. }
 assert (ZC:derives G (mass C H (atom CConversion) (Succ (atom CConversion)))).
 { apply ArithmeticReadbackMassConstructors.tag_fact;[exact HM|].
   eapply transitive;[apply ArithmeticReadbackMassConstructors.join_left|exact HS]. }
 pose proof (ArithmeticReadbackMassAssembly.function G C B H R m T n f u d g (Succ (atom SAppLeft)) p
 HM MN ZF HD SU BW BN BF BG) as HW.
 eapply ArithmeticReadbackMassAssembly.expand;
 [exact HM|exact MN|exact ZC|exact HW|exact HQ|exact HS|exact BN|exact BF|exact BO].
Defined.
Definition bounded_function G C B H R m T n f u d g c N z p b q l w
 (HM:derives G (ArithmeticCertificateMassProgram.model (carrier C) H))
 (MN:derives G (normal_model C B R m T))
 (HZ:derives G (mass C H (atom CConversion) z))
 (HD:derives G (supported C B H T WeakTarget n f d g p))
 (HQ:derives G (supported C B H T ReadN n (binary TApp g u) c N q))
 (SU:derives G (ArithmeticCheckerFacts.fact R m Scope [n;u]))
 (HL:derives G (Le (numeral 8) l)) (HO:derives G (Le q (bound l w b)))
 (HI:derives G (Le (ArithmeticReadbackMassConstructors.binary_mass z p b) (Exp l)))
 (HC:derives G (Le (Mul l (degree w)) C))
 (BN:derives G (Le n B)) (BF:derives G (Le (binary TApp f u) B))
 (BG:derives G (Le (binary TApp g u) B)) (BO:derives G (Le N B)) :
 derives G (supported C B H T ReadN n (binary TApp f u) (certificate d c) N (function_mass p q)).
Proof.
 eapply function;[exact HM|exact MN|exact HD|exact HQ|exact SU| |exact BN|exact BF|exact BG|exact BO].
 eapply transitive;[eapply (function_bound G l w z p b q HL)|].
 - exact (ArithmeticCertificateMassPositive.positive G (carrier C) H (atom CConversion) z HM HZ).
 - exact (ArithmeticCertificateMassPositive.positive G (carrier C) H d p HM (and_left _ _ _ HD)).
 - exact HO.
 - exact (global_bound G l w (ArithmeticReadbackMassConstructors.binary_mass z p b) C HI HC).
Defined.
Definition bounded_replacement G C B H R m T n t d u c v z p b q l w
 (HM:derives G (ArithmeticCertificateMassProgram.model (carrier C) H))
 (MN:derives G (normal_model C B R m T))
 (HZ:derives G (mass C H (atom CConversion) z))
 (HD:derives G (supported C B H T WeakTarget n t d u p))
 (HQ:derives G (supported C B H T ReadN n u c v q))
 (HO:derives G (Le q (bound l w b)))
 (HI:derives G (Le (ArithmeticReadbackMassConstructors.binary_mass z p b) (Exp l)))
 (HC:derives G (Le (Mul l (degree w)) C))
 (BN:derives G (Le n B)) (BT:derives G (Le t B)) (BV:derives G (Le v B)) :
 derives G (supported C B H T ReadN n t (binary CConversion d c) v (ArithmeticReadbackMassConstructors.binary_mass z p q)).
Proof.
 eapply ArithmeticReadbackMassAssembly.expand;
 [exact HM|exact MN|exact HZ|exact HD|exact HQ| |exact BN|exact BT|exact BV].
 eapply transitive;[apply ArithmeticReadbackMassConstructors.binary_budget;[apply input_bound|exact HO]|].
 exact (global_bound G l w (ArithmeticReadbackMassConstructors.binary_mass z p b) C HI HC).
Defined.
End ArithmeticReadbackMassExpansion.
