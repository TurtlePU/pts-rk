(** Close the bare codomain from the real shifted signed row. The fresh
    application has both beta leaves in the receiver. Only the single
    signed shift is consumed from the external shift construction. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticScopeConstructors ArithmeticModelCarrier.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticEquations Require Import AgreementScope.
From AgreementIntegration Require Import AgreementApplicationBudget AgreementApplicationResult AgreementProductView AgreementProjectedRows
 AgreementSelectorPath AgreementSymbolicProjection AgreementRebase AgreementOpenAbstraction AgreementOpenedCodomain AgreementWitnessJoin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Theorem codomain G p n a b c d A B C D L U v w (h:supply G p)
 (left:product_view G(p 0)(p 3)(Succ(p 2))(p 1)n a b A B L v)(right:product_view G(p 0)(p 3)(Succ(p 2))(p 1)n c d C D U w)
 O T V H W R K X Y J Z
 (shift_raw:derives G(model O T(Succ O)))(shift_table:derives G(TypingProgram.model V T(Succ O)H))
 (shifted:derives G(witness V H(Succ n)(v 12)(w 12)))
 (raw:derives G(model W R(Succ W)))(copy:derives G(TypingProgram.model V R(Succ W)K))
 (app:derives G(TypingProgram.model X R(Succ W)Y))(out:derives G(TypingProgram.model J R(Succ W)Z))
 (oroom:derives G(Le O W))(outer:derives G(Le(p 6)W))(small:derives G(Le(p 9)X))(le:derives G(Le V X))
 (orig_room:derives G(Le(Workspace.price(Add V fresh))W))
 (app_room:derives G(Le(receiver(capacity(Workspace.price(Add V fresh))V))X))(join_room:derives G(Le(tier 3 X)J)):
 derives G(witness J Z(Succ n)(v 10)(w 10)).
Proof.
 pose(first:=endpoint _ _ _ _ _ _ _ _ _ h left);pose(last:=endpoint _ _ _ _ _ _ _ _ _ h right).
 pose(l:=AgreementRebase.lift _ _ _ _ _ _ _ _ _ _ _ _ (large _ _ h)raw outer(compared _ _ h)app small first).
 pose(r:=AgreementRebase.lift _ _ _ _ _ _ _ _ _ _ _ _ (large _ _ h)raw outer(compared _ _ h)app small last).
 pose(m:=AgreementRebase.lift _ _ _ _ _ _ _ _ _ _ _ _ shift_raw raw oroom shift_table copy(reflexive _ _)shifted).
 pose(num:=natural_row G 5 _ _ (AgreementProjectedRows.small _ _ h)(digits _ _ h)0 ltac:(vm_compute;lia)).
 pose(nw:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (transitive _ _ _ _ (include_large _ _ h)outer)(AgreementProjectedRows.small _ _ h)raw num).
 pose(arg_room:=transitive _ _ _ _ (variable_address _ _ _ _ _ _ _ _ _ h left)(transitive _ _ _ _ (include_large _ _ h)outer)).
 pose(sc:=ArithmeticScopeConstructors.leaf G true W R (Succ n)(nc 0)Zero raw nw (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (zero G n))arg_room).
 exact(sandwich _ _ _ _ _ _ _ _ _ _ _ _ app out join_room l
 (lift_application _ _ _ _ _ _ _ _ _ _ _ copy app raw le orig_room app_room sc m) r).
Qed.
Print Assumptions codomain.
