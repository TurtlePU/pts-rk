(** The literal beta readback is assembled from its actual recursive
    readbacks. Shape premises and certificate capacities are derived;
    original raw scope/substitution and raw field bounds stay explicit. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticCertificateMassProgram ArithmeticReadbackMassDegree ArithmeticReadbackMassBudget
 ArithmeticReadbackMassCarrier ArithmeticReadbackMassConstructors ArithmeticReadbackMassQueries ArithmeticReadbackMassAssembly
 ArithmeticReadbackShapeSyntax ArithmeticReadbackShapes ArithmeticReadbackMassLinear.
Module ArithmeticReadbackMassBeta.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticReadbackMassDegree.ArithmeticReadbackMassDegree ArithmeticReadbackMassBudget.ArithmeticReadbackMassBudget
 ArithmeticReadbackMassCarrier.ArithmeticReadbackMassCarrier ArithmeticReadbackMassQueries.ArithmeticReadbackMassQueries
 ArithmeticReadbackMassLinear.ArithmeticReadbackMassLinear.

Definition certificate da du db:=binary CConversion (binary SContract da du) db.
Definition construct G C B H R m T n a b u da du v db A U N sa su sb
 (HM:derives G (ArithmeticCertificateMassProgram.model (carrier C) H))
 (MN:derives G (normal_model C B R m T))
 (DA:derives G (supported C B H T ArithmeticNormalizedProgram.ReadN n a da A sa))
 (DU:derives G (supported C B H T ArithmeticNormalizedProgram.ReadN n u du U su))
 (DB:derives G (supported C B H T ArithmeticNormalizedProgram.ReadN n v db N sb))
 (SA:derives G (ArithmeticCheckerFacts.fact R m Scope [n;a]))
 (SB:derives G (ArithmeticCheckerFacts.fact R m Scope [Succ n;b]))
 (SU:derives G (ArithmeticCheckerFacts.fact R m Scope [n;u]))
 (SV:derives G (ArithmeticCheckerFacts.fact R m Scope [n;v]))
 (SS:derives G (ArithmeticCheckerFacts.fact R m Substitute [Zero;u;b;v]))
 (BC:derives G (Le (beta_mass sa su sb) (mass_limit C)))
 (BN:derives G (Le n B)) (BT:derives G (Le (binary TApp (binary TLam a b) u) B))
 (BV:derives G (Le v B)) (BO:derives G (Le N B)) :
 derives G (supported C B H T ArithmeticNormalizedProgram.ReadN n (binary TApp (binary TLam a b) u)
 (certificate da du db) N (beta_mass sa su sb)).
Proof.
 pose proof (ArithmeticReadbackShapes.extract G (normal_limit C B) R m T ArithmeticReadbackShapeSyntax.Normal n a da A MN
 (and_right _ _ _ DA)) as HA.
 pose proof (ArithmeticReadbackShapes.extract G (normal_limit C B) R m T ArithmeticReadbackShapeSyntax.Normal n u du U MN
 (and_right _ _ _ DU)) as HU.
 assert (BW:derives G (Le (ArithmeticReadbackMassConstructors.binary_mass (Succ (atom SContract)) sa su) (mass_limit C))).
 { eapply transitive;[apply ArithmeticReadbackMassConstructors.join_left|].
   eapply transitive;[apply ArithmeticReadbackMassConstructors.join_right|exact BC]. }
 assert (ZS:derives G (mass C H (atom SContract) (Succ (atom SContract)))).
 { apply ArithmeticReadbackMassConstructors.tag_fact;[exact HM|].
   eapply transitive;[apply ArithmeticReadbackMassConstructors.join_left|exact BW]. }
 assert (ZC:derives G (mass C H (atom CConversion) (Succ (atom CConversion)))).
 { apply ArithmeticReadbackMassConstructors.tag_fact;[exact HM|].
   eapply transitive;[apply ArithmeticReadbackMassConstructors.join_left|exact BC]. }
 pose proof (ArithmeticReadbackMassAssembly.beta G C B H R m T n a b u da du v
 (Succ (atom SContract)) sa su HM MN ZS (and_left _ _ _ DA) (and_left _ _ _ DU)
 HA HU SA SB SU SS SV BW BN BT BV) as HW.
 eapply ArithmeticReadbackMassAssembly.expand;
 [exact HM|exact MN|exact ZC|exact HW|exact DB|exact BC|exact BN|exact BT|exact BO].
Defined.
Definition bounded_construct G C B H R m T n a b u da du v db A U N sa su sb l w s
 (HM:derives G (ArithmeticCertificateMassProgram.model (carrier C) H))
 (MN:derives G (normal_model C B R m T))
 (DA:derives G (supported C B H T ArithmeticNormalizedProgram.ReadN n a da A sa))
 (DU:derives G (supported C B H T ArithmeticNormalizedProgram.ReadN n u du U su))
 (DB:derives G (supported C B H T ArithmeticNormalizedProgram.ReadN n v db N sb))
 (SA:derives G (ArithmeticCheckerFacts.fact R m Scope [n;a]))
 (SB:derives G (ArithmeticCheckerFacts.fact R m Scope [Succ n;b]))
 (SU:derives G (ArithmeticCheckerFacts.fact R m Scope [n;u]))
 (SV:derives G (ArithmeticCheckerFacts.fact R m Scope [n;v]))
 (SS:derives G (ArithmeticCheckerFacts.fact R m Substitute [Zero;u;b;v]))
 (HL:derives G (Le (numeral 8) l)) (HS:derives G (Le (Succ Zero) s))
 (HA:derives G (Le sa s)) (HU:derives G (Le su (Exp l)))
 (HB:derives G (Le sb (bound l w s))) (HI:derives G (Le s (Exp l)))
 (HC:derives G (Le (Mul l (degree (Succ w))) C))
 (BN:derives G (Le n B)) (BT:derives G (Le (binary TApp (binary TLam a b) u) B))
 (BV:derives G (Le v B)) (BO:derives G (Le N B)) :
 derives G (supported C B H T ArithmeticNormalizedProgram.ReadN n (binary TApp (binary TLam a b) u)
 (certificate da du db) N (beta_mass sa su sb)).
Proof.
 eapply construct;
 [exact HM|exact MN|exact DA|exact DU|exact DB|exact SA|exact SB|exact SU|exact SV|exact SS| |exact BN|exact BT|exact BV|exact BO].
 eapply transitive;[exact (beta_bound G l w s sa su sb HL HS HA HU HB)|].
 exact (global_bound G l (Succ w) s C HI HC).
Defined.
End ArithmeticReadbackMassBeta.
