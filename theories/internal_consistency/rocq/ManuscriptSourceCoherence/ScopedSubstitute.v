(** The original operand scope supplies every Code guard needed for the
    translated substitution. The two service widths stay fixed. *)
From Stdlib Require Import List.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptSourceCoherence Require Import UntaggedRows UntaggedSubstitute UntaggedScope SubstituteState SubstituteView.
From ManuscriptArithmeticPass Require RawViews Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticScopeSerialization ArithmeticSerializationBounds ArithmeticUniversalBlocks
 ArithmeticAdditionCancellation ArithmeticDigitBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Theorem from_rows G e n k u x y v t z (F:derives G(models e))(S:derives G(RawViews.sc(e 1)(e 2)n u))
 (O:derives G(old e k u x y))(A:derives G(tag e u v))(B:derives G(tag e x t))(C:derives G(tag e y z)):
 derives G(output e k v t z).
Proof.
 pose(scope:=UntaggedScope.from_rows _ _ _ _ _ F S A).
 assert(guard:derives G(code e v))by(eapply(ArithmeticScopeSerialization.scope_code _ (e 4)(e 5) _ _ n);[get_field F|get_field F|get_field F|exact scope]).
 eapply(from_input _ _ _ _ _ _ _ _ _ F).
 apply and_intro;[exact O|apply and_intro;[exact A|apply and_intro;[exact B|apply and_intro;assumption]]].
Qed.
Definition params W R H U P X K i:=nth i[width W;W;R;H;U;P;X;K]Zero.
Theorem at_width G W R H U P X K n k u x y v t z
 (raw:derives G(model W R(Succ W)))(tags:derives G(Untagged.table(width W)H))
 (middle:derives G(model U P(Succ U)))(dst:derives G(model X K(Succ X)))
 (shift_room:derives G(Le(Workspace.price(width W))U))(incl:derives G(Le U X))
 (serial:derives G(Le(ArithmeticSerializationBounds.limit U)X))
 (S:derives G(RawViews.sc W R n u))(O:derives G(graph W R k u x y))
 (A:derives G(Untagged.row(width W)H u v))(B:derives G(Untagged.row(width W)H x t))(C:derives G(Untagged.row(width W)H y z)):
 derives G(graph X K k v t z).
Proof.
 eapply(from_rows _ (params W R H U P X K)n k u x y v t z);[|exact S|exact O|exact A|exact B|exact C].
 repeat first[exact raw|exact tags|exact middle|exact dst|exact shift_room|exact incl|exact serial|apply reflexive|apply and_intro].
Qed.
Definition matrix (a:env):=let e:=params(a 0)(a 1)(a 2)(a 3)(a 4)(a 5)(a 6) in
 Imp(models e)(Imp(RawViews.sc(e 1)(e 2)(a 7)(a 9))(Imp(old e(a 8)(a 9)(a 10)(a 11))
 (Imp(tag e(a 9)(a 12))(Imp(tag e(a 10)(a 13))(Imp(tag e(a 11)(a 14))(output e(a 8)(a 12)(a 13)(a 14))))))).
Definition sentence:=ArithmeticQuantifierBlocks.alls 15(matrix Var).
Theorem universal:derives [] sentence.
Proof. do 15 apply all_intro;do 6 apply imp_intro.
 eapply(from_rows _ (params(Var 0)(Var 1)(Var 2)(Var 3)(Var 4)(Var 5)(Var 6))(Var 7)(Var 8)(Var 9)(Var 10)(Var 11)(Var 12)(Var 13)(Var 14));
 first[apply here|apply under,here|apply under,under,here|apply under,under,under,here|
 apply under,under,under,under,here|apply under,under,under,under,under,here].
Qed.
Print Assumptions at_width.
Print Assumptions universal.
