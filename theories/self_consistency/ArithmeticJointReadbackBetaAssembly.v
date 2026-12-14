(** The literal beta readback is assembled from its actual recursive
    readbacks. Shape premises and certificate capacities are derived;
    original raw scope/substitution and raw field bounds stay explicit. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticCertificateMassProgram ArithmeticReadbackMassDegree ArithmeticReadbackMassBudget
 ArithmeticReadbackMassCarrier ArithmeticReadbackMassConstructors ArithmeticReadbackMassQueries ArithmeticReadbackMassAssembly
 ArithmeticReadbackShapeSyntax ArithmeticReadbackShapes ArithmeticReadbackMassLinear.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportAssembly ArithmeticNormalizedFacts.
Module ArithmeticJointReadbackBetaAssembly.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticReadbackMassDegree.ArithmeticReadbackMassDegree ArithmeticReadbackMassBudget.ArithmeticReadbackMassBudget
 ArithmeticReadbackMassCarrier.ArithmeticReadbackMassCarrier ArithmeticReadbackMassQueries.ArithmeticReadbackMassQueries
 ArithmeticReadbackMassLinear.ArithmeticReadbackMassLinear.

Definition certificate da du db:=binary CConversion (binary SContract da du) db.
Definition construct G C B H R m V T n a b u da du v db A U N sa su sb
 (HM:derives G (ArithmeticCertificateMassProgram.model (carrier C) H))
 (MN:derives G (ArithmeticNormalizedFacts.model V R m T (Succ V)))
 (CV:derives G (Le (normal_limit C B) V))
 (DA:derives G (ArithmeticReadbackSupportAssembly.evidence C H V T ArithmeticNormalizedProgram.ReadN n a da A sa))
 (DU:derives G (ArithmeticReadbackSupportAssembly.evidence C H V T ArithmeticNormalizedProgram.ReadN n u du U su))
 (DB:derives G (ArithmeticReadbackSupportAssembly.evidence C H V T ArithmeticNormalizedProgram.ReadN n v db N sb))
 (SA:derives G (ArithmeticCheckerFacts.fact R m Scope [n;a]))
 (SB:derives G (ArithmeticCheckerFacts.fact R m Scope [Succ n;b]))
 (SU:derives G (ArithmeticCheckerFacts.fact R m Scope [n;u]))
 (SV:derives G (ArithmeticCheckerFacts.fact R m Scope [n;v]))
 (SS:derives G (ArithmeticCheckerFacts.fact R m Substitute [Zero;u;b;v]))
 (BC:derives G (Le (beta_mass sa su sb) (mass_limit C)))
 (BN:derives G (Le n B)) (BT:derives G (Le (binary TApp (binary TLam a b) u) B))
 (BV:derives G (Le v B)) (BO:derives G (Le N B)) :
 derives G (ArithmeticReadbackSupportAssembly.evidence C H V T ArithmeticNormalizedProgram.ReadN n (binary TApp (binary TLam a b) u)
 (certificate da du db) N (beta_mass sa su sb)).
Proof.
 pose proof (ArithmeticReadbackShapes.extract G V R m T ArithmeticReadbackShapeSyntax.Normal n a da A MN
 (and_right _ _ _ DA)) as HA.
 pose proof (ArithmeticReadbackShapes.extract G V R m T ArithmeticReadbackShapeSyntax.Normal n u du U MN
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
 pose proof (ArithmeticReadbackSupportAssembly.beta G C B H R m V T n a b u da du v
 (Succ (atom SContract)) sa su HM MN CV ZS (and_left _ _ _ DA) (and_left _ _ _ DU)
 HA HU SA SB SU SS SV BW BN BT BV) as HW.
 eapply ArithmeticReadbackSupportAssembly.expand;
 [exact HM|exact MN|exact CV|exact ZC|exact HW|exact DB|exact BC|exact BN|exact BT|exact BO].
Defined.
End ArithmeticJointReadbackBetaAssembly.
Print Assumptions ArithmeticJointReadbackBetaAssembly.construct.
