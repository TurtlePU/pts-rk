(** Construct the original readback facts together with actual mass facts.
    Certificate query bounds are derived. Raw term/context bounds and the
    original external scope/substitution facts remain explicit. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticBinaryConstructors ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases
 ArithmeticReadbackConstructors ArithmeticWeakReadbackConstructors ArithmeticCertificateMassProgram
 ArithmeticReadbackMassCarrier ArithmeticReadbackMassConstructors ArithmeticReadbackMassQueries.
Module ArithmeticReadbackMassAssembly.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticReadbackFunctionSyntax.ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases
 ArithmeticReadbackMassCarrier.ArithmeticReadbackMassCarrier ArithmeticReadbackMassQueries.ArithmeticReadbackMassQueries.

Definition leaf G variable C B H R m T n a
 (HM:derives G (ArithmeticCertificateMassProgram.model (carrier C) H))
 (MN:derives G (normal_model C B R m T))
 (HF:derives G (ArithmeticCheckerFacts.fact R m Scope [n;unary (ArithmeticReadbackConstructors.leaf_tag variable) a]))
 (HN:derives G (Le n B)) (HT:derives G (Le (unary (ArithmeticReadbackConstructors.leaf_tag variable) a) B))
 (HS:derives G (Le (Succ (atom (ArithmeticReadbackConstructors.leaf_tag variable))) (mass_limit C))) :
 derives G (supported C B H T ReadA n (unary (ArithmeticReadbackConstructors.leaf_tag variable) a)
 (atom (ArithmeticReadbackConstructors.leaf_tag variable)) (unary (ArithmeticReadbackConstructors.leaf_tag variable) a)
 (Succ (atom (ArithmeticReadbackConstructors.leaf_tag variable)))).
Proof.
 pose proof (ArithmeticReadbackMassConstructors.tag_fact G C H _ HM HS) as HC.
 apply and_intro;[exact HC|].
 eapply ArithmeticReadbackConstructors.leaf;[exact MN|exact HF|].
 exact (query_bound G C B H ReadA _ _ _ _ _ HM HC HS HN HT HT).
Defined.
Definition atomic G C B H R m T n t d v z a
 (HM:derives G (ArithmeticCertificateMassProgram.model (carrier C) H))
 (MN:derives G (normal_model C B R m T))
 (HZ:derives G (mass C H (atom CVar) z))
 (HA:derives G (supported C B H T ReadA n t d v a))
 (HS:derives G (Le (ArithmeticReadbackMassConstructors.unary_mass z a) (mass_limit C)))
 (HN:derives G (Le n B)) (HT:derives G (Le t B)) (HV:derives G (Le v B)) :
 derives G (supported C B H T ReadN n t (unary CVar d) v (ArithmeticReadbackMassConstructors.unary_mass z a)).
Proof.
 pose proof (ArithmeticReadbackMassConstructors.unary G C H CVar d z a HM HZ (and_left _ _ _ HA) HS) as HC.
 apply and_intro;[exact HC|].
 eapply ArithmeticReadbackConstructors.atomic;[exact MN|eapply and_right;exact HA|].
 exact (query_bound G C B H ReadN _ _ _ _ _ HM HC HS HN HT HV).
Defined.
Definition node G q C B H R m T n a b da db x y z sa sb
 (HM:derives G (ArithmeticCertificateMassProgram.model (carrier C) H))
 (MN:derives G (normal_model C B R m T))
 (HZ:derives G (mass C H (atom (certificate_tag q)) z))
 (HA:derives G (supported C B H T (op (first_normal q)) n a da x sa))
 (HB:derives G (supported C B H T ReadN (next q n) b db y sb))
 (HS:derives G (Le (ArithmeticReadbackMassConstructors.binary_mass z sa sb) (mass_limit C)))
 (HN:derives G (Le n B)) (HT:derives G (Le (binary (tag q) a b) B))
 (HV:derives G (Le (binary (tag q) x y) B)) :
 derives G (supported C B H T (op (normal q)) n (binary (tag q) a b)
 (binary (certificate_tag q) da db) (binary (tag q) x y) (ArithmeticReadbackMassConstructors.binary_mass z sa sb)).
Proof.
 pose proof (ArithmeticReadbackMassConstructors.binary G C H (certificate_tag q) da db z sa sb HM HZ
 (and_left _ _ _ HA) (and_left _ _ _ HB) HS) as HC.
 apply and_intro;[exact HC|].
 eapply ArithmeticReadbackConstructors.node;[exact MN|eapply and_right;exact HA|eapply and_right;exact HB|].
 exact (query_bound G C B H (op (normal q)) _ _ _ _ _ HM HC HS HN HT HV).
Defined.
Definition expand G C B H R m T n t d u e v z a b
 (HM:derives G (ArithmeticCertificateMassProgram.model (carrier C) H))
 (MN:derives G (normal_model C B R m T))
 (HZ:derives G (mass C H (atom CConversion) z))
 (HD:derives G (supported C B H T WeakTarget n t d u a))
 (HE:derives G (supported C B H T ReadN n u e v b))
 (HS:derives G (Le (ArithmeticReadbackMassConstructors.binary_mass z a b) (mass_limit C)))
 (HN:derives G (Le n B)) (HT:derives G (Le t B)) (HV:derives G (Le v B)) :
 derives G (supported C B H T ReadN n t (binary CConversion d e) v (ArithmeticReadbackMassConstructors.binary_mass z a b)).
Proof.
 pose proof (ArithmeticReadbackMassConstructors.binary G C H CConversion d e z a b HM HZ
 (and_left _ _ _ HD) (and_left _ _ _ HE) HS) as HC.
 apply and_intro;[exact HC|].
 eapply ArithmeticWeakReadbackConstructors.expand;[exact MN|eapply and_right;exact HD|eapply and_right;exact HE|].
 exact (query_bound G C B H ReadN _ _ _ _ _ HM HC HS HN HT HV).
Defined.
Definition function G C B H R m T n f u d g z a
 (HM:derives G (ArithmeticCertificateMassProgram.model (carrier C) H))
 (MN:derives G (normal_model C B R m T))
 (HZ:derives G (mass C H (atom SAppLeft) z))
 (HD:derives G (supported C B H T WeakTarget n f d g a))
 (HU:derives G (ArithmeticCheckerFacts.fact R m Scope [n;u]))
 (HS:derives G (Le (ArithmeticReadbackMassConstructors.unary_mass z a) (mass_limit C)))
 (HN:derives G (Le n B)) (HT:derives G (Le (binary TApp f u) B)) (HV:derives G (Le (binary TApp g u) B)) :
 derives G (supported C B H T WeakTarget n (binary TApp f u) (unary SAppLeft d) (binary TApp g u)
 (ArithmeticReadbackMassConstructors.unary_mass z a)).
Proof.
 pose proof (ArithmeticReadbackMassConstructors.unary G C H SAppLeft d z a HM HZ (and_left _ _ _ HD) HS) as HC.
 apply and_intro;[exact HC|].
 eapply ArithmeticWeakReadbackConstructors.function;[exact MN|eapply and_right;exact HD|exact HU|].
 exact (query_bound G C B H WeakTarget _ _ _ _ _ HM HC HS HN HT HV).
Defined.
Definition beta G C B H R m T n a b u d e v z sd se
 (HM:derives G (ArithmeticCertificateMassProgram.model (carrier C) H))
 (MN:derives G (normal_model C B R m T))
 (HZ:derives G (mass C H (atom SContract) z))
 (MD:derives G (mass C H d sd)) (ME:derives G (mass C H e se))
 (HD:derives G (ArithmeticNormalizedFacts.fact T (Succ (normal_limit C B)) NShape [d]))
 (HE:derives G (ArithmeticNormalizedFacts.fact T (Succ (normal_limit C B)) NShape [e]))
 (HA:derives G (ArithmeticCheckerFacts.fact R m Scope [n;a]))
 (HB:derives G (ArithmeticCheckerFacts.fact R m Scope [Succ n;b]))
 (HU:derives G (ArithmeticCheckerFacts.fact R m Scope [n;u]))
 (HF:derives G (ArithmeticCheckerFacts.fact R m Substitute [Zero;u;b;v]))
 (HV:derives G (ArithmeticCheckerFacts.fact R m Scope [n;v]))
 (HS:derives G (Le (ArithmeticReadbackMassConstructors.binary_mass z sd se) (mass_limit C)))
 (BN:derives G (Le n B)) (BT:derives G (Le (binary TApp (binary TLam a b) u) B)) (BV:derives G (Le v B)) :
 derives G (supported C B H T WeakTarget n (binary TApp (binary TLam a b) u) (binary SContract d e) v
 (ArithmeticReadbackMassConstructors.binary_mass z sd se)).
Proof.
 pose proof (ArithmeticReadbackMassConstructors.binary G C H SContract d e z sd se HM HZ MD ME HS) as HC.
 apply and_intro;[exact HC|].
 eapply ArithmeticWeakReadbackConstructors.beta;[exact MN|exact HD|exact HE|exact HA|exact HB|exact HU|exact HF|exact HV|].
 exact (query_bound G C B H WeakTarget _ _ _ _ _ HM HC HS BN BT BV).
Defined.
End ArithmeticReadbackMassAssembly.
