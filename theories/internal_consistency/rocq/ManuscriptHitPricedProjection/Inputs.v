(** Pay the six registers read by a selector using its original product
    erasure. In particular the unshifted domain and abstraction are recovered
    from their own physical children. *)
From Stdlib Require Import List Lia.
From AgreementIntegration Require Import AgreementProjectedRows AgreementProductSelectors AgreementProductView.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingProgram.
From ManuscriptPricedErasure Require Price Erasure.
From ManuscriptProjectionCost Require Projected Payload.
From ManuscriptPricedJoin Require Pair Key.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptPassCertificateCost Require Double.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticEquality.
Import ListNotations StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation Q:=Double.ceiling.
Definition abstraction:=Key.binary_key TLam Key.dummy (Key.field 0).
Definition height j:=Storage.steps (Key.fee abstraction)(Price.height j).
Lemma registers G p n a b A B L v j (S:supply G p)
 (P:product_view G(p 0)(p 3)(Succ(p 2))(p 1)n a b A B L v)
 (code:derives G(erases(p 0)(p 1)n(prod a b A B)L))(size:derives G(Le(prod a b A B)(Q j))):
 Projected.fits G(Q(height j))v.
Proof.
 pose(short:=fun d t y (c:derives G(erases(p 0)(p 1)d t y))(b:derives G(Le t(Q j)))=>
   Erasure.bound G _ _ _ _ d t y j (AgreementProjectedRows.original _ _ S)(AgreementProjectedRows.source _ _ S)c b).
 pose(full:=short _ _ _ code size);pose(parts:=Payload.input_parts G a b A B).
 pose(dom:=short _ _ _ (domain_row _ _ _ _ _ _ _ _ _ _ _ _ P)(transitive _ _ _ _ (fst parts)size)).
 pose(cod:=short _ _ _ (codomain_row _ _ _ _ _ _ _ _ _ _ _ _ P)(transitive _ _ _ _ (snd parts)size)).
 pose(widen:=Double.bump (Key.fee abstraction) G (Price.height j)).
 assert(visible:forall i,In i [7;8;11;12]->derives G(Le(v i)(Q(height j)))).
 { intros i m;eapply transitive;[exact(Payload.parts G v i m)|].
   eapply transitive;[eapply left_equality;[exact(ArithmeticEquality.symmetry _ _ _ (whole _ _ _ _ _ _ _ _ _ _ _ _ P))|exact full]|exact widen]. }
 intros [|[|[|[|[|[|i]]]]]].
 - exact(visible 7 ltac:(cbn;tauto)).
 - exact(visible 8 ltac:(cbn;tauto)).
 - exact(visible 11 ltac:(cbn;tauto)).
 - exact(visible 12 ltac:(cbn;tauto)).
 - exact(transitive _ _ _ _ dom widen).
 - exact(Key.paid abstraction G(fun _=>v 10)(Price.height j)(fun _=>cod)).
 - destruct i;apply zero.
Qed.
Eval vm_compute in (Key.fee abstraction).
Print Assumptions registers.
