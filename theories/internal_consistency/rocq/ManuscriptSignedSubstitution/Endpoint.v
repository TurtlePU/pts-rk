(** Uniform substitution of an arbitrary erased operand into a written
    signed equation at any admissible cutoff, including beneath binders. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds ArithmeticAdditionCancellation.
From ManuscriptPassCertificateCost Require Double Nested.
From ManuscriptObservationCost Require Import RowInduction Payment.
From ManuscriptArithmeticEquations Require EquationProgram EquationRows.
From ManuscriptSignedSubstitution Require Export Core Contract.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation act:=RoundLogic.mapped.
Theorem from_rows G e b n k z d s t x y(F:derives G(setup e))(old:derives G(fact(e 1)(Succ(e 0))(opcode_of b)[Succ n;d;s;t]))
 (A:derives G(active e n k z))(L:derives G(cut e k z s x))(R:derives G(cut e k z t y)):derives G(answer e b n d x y).
Proof. exact(Core.from_rows Contract.beta G e b n k z d s t x y F old A L R). Qed.
Theorem signed G e n k z d s t x y(F:derives G(setup e))(old:derives G(fact(e 1)(Succ(e 0))Tree[Succ n;d;s;t]))
 (kn:derives G(Le k n))(scope:derives G(sc(e 4)(e 5)n z))(base:derives G(Le z(e 16)))
 (L:derives G(cut e k z s x))(R:derives G(cut e k z t y)):derives G(answer e true n d x y).
Proof. eapply(from_rows _ e true _ _ _ _ _ _ _ _ F old);[apply and_intro;[exact kn|apply and_intro;[exact scope|]]|exact L|exact R].
 eapply transitive;[exact base|]. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply(ArithmeticTermTowerBounds.increasing 2)]. Qed.
Print Assumptions from_rows.
Print Assumptions signed.
