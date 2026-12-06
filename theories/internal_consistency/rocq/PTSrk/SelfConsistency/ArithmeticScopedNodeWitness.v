(** Construct an initial bounded node witness from an actual original Scope
    fact. The bound comes from the input code, not an assumed size certificate. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermNodesProgram ArithmeticTermNodesBounds
 ArithmeticTermNodesSyntax ArithmeticTermNodesTotality ArithmeticBoundedTermNodes.
Module ArithmeticScopedNodeWitness.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.

Definition bounded G W R C H n t B
 (MR:derives G (model W R (Succ W)))
 (MN:derives G (ArithmeticTermNodesProgram.model C H))
 (HC:derives G (Le (ArithmeticTermNodesBounds.limit W) C))
 (HS:derives G (fact R (Succ W) Scope [n;t])) (HB:derives G (Le t B)) :
 derives G (ArithmeticBoundedTermNodes.entry C H B t).
Proof.
 pose proof (ArithmeticTermNodesTotality.total G W R C H n t MR MN HC HS) as HT.
 pose proof (renaming _ _ Datatypes.S HB) as PB;cbn [rename_formula] in PB.
 eapply ex_elim;[exact HT|];unfold shift_formula;rewrite ArithmeticBoundedTermNodes.entry_rename.
 eapply ArithmeticBoundedTermNodes.introduce.
 - eapply transitive;[eapply and_left;apply here|relax PB].
 - eapply and_right;eapply and_right;apply here.
Defined.
End ArithmeticScopedNodeWitness.
Print Assumptions ArithmeticScopedNodeWitness.bounded.
