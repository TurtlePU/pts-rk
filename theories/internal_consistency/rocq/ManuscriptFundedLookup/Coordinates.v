(** Any object formula may be transferred between two decodings of one digit. *)
From Stdlib Require Import List Lia.
From ManuscriptFundedLookup Require Digit.
From ManuscriptCutTip Require TipState.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundPath.
From PTSrk.SelfConsistency Require Import ArithmeticEquality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic.
Lemma unshift xs t:map(subst_term(replace_zero t))(map shift_term xs)=xs.
Proof. induction xs;cbn [map];[reflexivity|rewrite ArithmeticEquality.instantiate_shift_term,IHxs;reflexivity]. Qed.
Lemma field G A p xs ys a b (eq:derives G(Eq a b)) (old:derives G(RoundLogic.call A(xs++a::ys)p)):
 derives G(RoundLogic.call A(xs++b::ys)p).
Proof. pose(F:=RoundLogic.call A(map shift_term xs++Var 0::map shift_term ys)(mapped shift_term p)).
 assert(at_field:forall t, inst t F=RoundLogic.call A(xs++t::ys)p).
 { intros;unfold F,inst;rewrite call_sub,map_app;cbn [map subst_term replace_zero];rewrite !unshift;
   apply call_ext;intro;apply ArithmeticEquality.instantiate_shift_term. }
 pose proof(eq_subst G a b F)as move;rewrite !at_field in move;exact(move eq old).
Qed.
Theorem respects A:Digit.respects A.
Proof.
 intros G p v w i same h;pose(eq:=fun j Hj=>TipState.coordinate G v w j Hj same).
 pose(h0:=field G A p [] [v 1;v 2;v 3;v 4;i] _ _ (eq 0 ltac:(lia))h).
 pose(h1:=field G A p [w 0] [v 2;v 3;v 4;i] _ _ (eq 1 ltac:(lia))h0).
 pose(h2:=field G A p [w 0;w 1] [v 3;v 4;i] _ _ (eq 2 ltac:(lia))h1).
 pose(h3:=field G A p [w 0;w 1;w 2] [v 4;i] _ _ (eq 3 ltac:(lia))h2).
 exact(field G A p [w 0;w 1;w 2;w 3] [i] _ _ (eq 4 ltac:(lia))h3).
Qed.
