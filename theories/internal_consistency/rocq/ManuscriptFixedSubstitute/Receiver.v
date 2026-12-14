(** The caller supplies the real models. Every numerical guard of the erasure
    substitution induction and its donor follows from the two source widths. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticTermTowerBounds.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptErasureSubstitute Require Frame.
From ManuscriptFixedSubstitute Require Import Prices Provider.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Opaque ArithmeticTermTowerBounds.iterate.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation md w r:=(model w r(Succ w)).
Local Abbreviation sm w r v h:=(TypingProgram.model v r(Succ w)h).
Record tables G z V H W R (q:nat->term):Type:=built {
 input_raw:derives G(md W R); input_six:derives G(sm W R V H);
 answer_raw:derives G(md(it answer z)(q 0)); output_six:derives G(sm(it raw z)(q 5)(it six z)(q 1));
 base_raw:derives G(md(it base z)(q 2)); scope_raw:derives G(md(it scopes z)(q 3));
 shift_raw:derives G(md(it shifts z)(q 4)); output_raw:derives G(md(it raw z)(q 5));
 seed_raw:derives G(md(it seed z)(q 6)); donor_six:derives G(sm(it donor z)(q 8)(it donor z)(q 7));
 donor_raw:derives G(md(it donor z)(q 8))
}.
Lemma collect G e qs (each:forall r,derives G(Frame.row e r)):derives G(Frame.rows e qs).
Proof. induction qs as [|r rs ih];[apply eq_reflexivity|exact(and_intro _ _ _ (each r)ih)]. Qed.
Theorem funded G z V H W R q (v:derives G(Le V z))(w:derives G(Le W z))(m:tables G z V H W R q):
 derives G(Provider.funding(layout z V H W R q)).
Proof.
 destruct m as [raw0 six0 ans out b s l r k donor6 donor0].
 unfold Provider.funding;apply and_intro.
 - apply(collect G (layout z V H W R q)Frame.all_requests);intro op;destruct op.
   1:exact six0. 1:exact raw0. 1:exact ans. 1:exact out. 1:exact b. 1:exact s. 1:exact l. 1:exact r. 1:exact k.
   all:match goal with |-derives _ (Frame.row _ ?op)=>exact(geometry G z V H W R q op eq_refl v w)end.
 - exact(and_intro _ _ _ donor0(and_intro _ _ _ donor6(and_intro _ _ _ v(and_intro _ _ _ w(donor_price G z))))).
Qed.
Print Assumptions funded.
