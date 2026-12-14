(** Recover the two *given* original substitutions at the compact donor.
    The two raw rows and the replacement scope may come from different tables. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionCrossModel ArithmeticCallArguments ArithmeticSourceModelWitnesses
 ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticCallBounds.
From ManuscriptObservationCost Require Payment.
From ManuscriptSignedSubstitution Require Export Endpoint Inputs.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation act:=RoundLogic.mapped.
Theorem from_rows G e b Wz Rz Wl Rl Wr Rr n k z d s t x y
 (F:derives G(setup e))(old:derives G(fact(e 1)(Succ(e 0))(opcode_of b)[Succ n;d;s;t]))
 (input:derives G(raw Wz Rz))(left_model:derives G(raw Wl Rl))(right_model:derives G(raw Wr Rr))
 (kn:derives G(Le k n))(scope:derives G(sc Wz Rz n z))(size:derives G(Le z(e 16)))
 (L:derives G(fact Rl(Succ Wl)Substitute[k;z;s;x]))(R:derives G(fact Rr(Succ Wr)Substitute[k;z;t;y])):
 derives G(answer e b n d x y).
Proof.
 pose(rows:=Inputs.prepare G e b Wz Rz Wl Rl Wr Rr n k z d s t x y F old input left_model right_model kn scope size L R).
 exact(Endpoint.from_rows G e b n k z d s t x y F old (and_left _ _ _ rows)
  (and_left _ _ _(and_right _ _ _ rows))(and_right _ _ _(and_right _ _ _ rows))).
Qed.
Print Assumptions from_rows.
