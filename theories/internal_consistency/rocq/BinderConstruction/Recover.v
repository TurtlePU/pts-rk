(** Construct the adjacent cancelling Substitute row from the original Shift
    and the scopes used by the bounded original substitution algorithm. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticEquality.
From BinderConstruction Require Index Adjacent.
From PTSrk.SelfConsistency Require Import ArithmeticExistingRawSubstitution ArithmeticRawSubstitutionModelSyntax
 ArithmeticModelCarrier ArithmeticFactTransport ArithmeticCallArguments ArithmeticSourceModelWitnesses.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row R W := (fact R (Succ W)).
Local Abbreviation rn := rename_term.
Theorem construct G V R W S n k w t x
 (md:derives G(model V R (Succ V))) (big:derives G(model W S (Succ W)))
 (le:derives G(Le V W)) (room:derives G(Le (ArithmeticRawSubstitutionModelSyntax.target V) W))
 (ix:derives G(Index.at_index W S k w))
 (arg:derives G(row R V Scope[n;w])) (body:derives G(row R V Scope[Succ n;x]))
 (cut:derives G(Le k n)) (shift:derives G(row R V Shift[Succ k;t;x])) :
 derives G(row S W Substitute[k;w;x;t]).
Proof.
 pose(sh:=ArithmeticModelCarrier.original_fact G V W R S _ _ le md big shift).
 pose(out:=ArithmeticExistingRawSubstitution.construct G V R W S n k w x md big room arg body cut).
 eapply ex_elim;[exact out|]. unfold shift_formula;rewrite fact_rename;cbn [map].
 match goal with |-derives (?H::?C) _=>pose(mv:=ArithmeticSourceModelWitnesses.under_binder G H);pose(found:=and_right _ _ _(here C H)) end.
 pose proof(mv _ big) as mb;rewrite model_rename in mb.
 pose proof(mv _ sh) as shifted;rewrite fact_rename in shifted;cbn [map rename_term] in shifted.
 pose proof(mv _ ix) as idx;rewrite Index.index_ren in idx.
 pose(eq:=Adjacent.cancel _ _ _ _ _ _ _ _ mb idx shifted found).
 eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact eq|exact found].
Qed.
Print Assumptions construct.
