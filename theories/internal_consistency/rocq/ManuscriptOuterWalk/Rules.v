(** Physical constructor handlers use the exact seven fields of the old typing row. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptPositiveRouting Require HitTyping RoundBudget.
From ManuscriptOuterWalk Require Answer Schema.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic.
Definition head k a i:=nth i(snd(head_row k a))Zero.
Definition key k a:=head k a 3.
Definition positive k:=forall G e a marks x y count,let b:=head k a in
 derives G(HitTyping.models e)->derives G(RoundBudget.funding e)->derives G(Schema.past e(b 3))->
 derives G(HitTyping.incoming e(b 0)(b 1)(b 2)(b 3)(b 4)marks(b 5)(b 6))->
 derives G(HitTyping.pass e(b 4)marks x y count)->
 premises G(e 13)(Succ(e 12))(recursive_rows k a)->premises G(e 11)(Succ(e 10))(original k a)->
 derives G(Le(Succ Zero)count)->derives G(Answer.result e(b 0)(b 1)(b 2)(b 3)(b 4)x y(b 5)(b 6)).
Definition unchanged:=forall G e n D E old s h T g x y count,
 derives G(HitTyping.models e)->derives G(RoundBudget.funding e)->
 derives G(HitTyping.incoming e n D E old s h T g)->derives G(HitTyping.pass e s h x y count)->
 derives G(Eq count Zero)->derives G(Answer.result e n D E old s x y T g).
