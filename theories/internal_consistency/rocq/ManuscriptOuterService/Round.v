(** Recover the tables and the actual pass of the earlier round before
    projecting its selected result into the receiving round. *)
From Stdlib Require Import List.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptRoundPropagation Require Actions TapeFold.
From ManuscriptPositiveRouting Require HitTyping RoundBudget.
From ManuscriptOuterWalk Require Answer.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation L:=and_left.
Local Abbreviation R:=and_right.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).

Definition produce:=forall G e n D E old s marks T g x y count,
 derives G(HitTyping.models e)->derives G(RoundBudget.funding e)->
 derives G(HitTyping.incoming e n D E old s marks T g)->derives G(HitTyping.pass e s marks x y count)->
 derives G(Answer.result e n D E old s x y T g).
Lemma output_ren p b x y f:rename_formula f(Actions.output p b x y)=
 Actions.output (act f p)(act f b)(rn f x)(rn f y).
Proof. unfold Actions.output;rewrite locals_ren,map_app,TapeFold.front_map;reflexivity. Qed.

Theorem preserve (make:produce):Actions.preserve_positive.
Proof.
 intros G p v b H q k s marks x y c earlier local pos.
 pose(range:=RoundBudget.head_range _ _ _ _ _ _ _ _ _ _ _ _ earlier local).
 destruct earlier as [old bm fits ev w old_raw service table covered raw scoped labeled actual].
 pose(e:=RoundBudget.parameters b H k old w service table v).
 pose(fixed:=L _ _ _ local);pose(models:=L _ _ _(R _ _ _ local));pose(history:=R _ _ _(R _ _ _ local)).
 pose(M:=RoundBudget.setup _ _ _ _ _ _ _ _ _ _ fixed range bm fits covered
   (L _ _ _ actual)models(L _ _ _ history)).
 pose(F:=RoundBudget.funded G b H k old w service table v fixed fits covered).
 rewrite RoundBudget.fund_sub in F.
 pose(selected:=make G e (p 0)(p 1)(p 2)q s marks(p 3)(p 4)x y c M F(L _ _ _ ev)(L _ _ _(R _ _ _ actual))).
 eapply(Answer.read _ _ _ _ _ _ _ _ _ _ _ _ selected).
 intros J f mv key l r eq row;rewrite output_ren.
 exact(Actions.put J (act f p)(act f b)key(rn f x)(rn f y)(L _ _ _ row)).
Qed.
Print Assumptions preserve.
