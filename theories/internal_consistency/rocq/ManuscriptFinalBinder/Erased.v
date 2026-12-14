(** Recover a child subject's Code in the actual six table. Bound the
    erased wire by its full syntax, independently of the child certificate. *)
From Stdlib Require Import List Lia.
From ManuscriptDeletionSeed Require SeedTyping.
From ManuscriptCompactGuards Require Guards.
From ManuscriptArithmeticTyping Require TypingProgram GradeInduction TypingViews.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Theorem select G B W R V H n D E q x T g Z
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (row:derives G(GradeInduction.typed V H n D E q x T g))
 (nr:le G n B)(size:le G x B)(rw:le G(it 290 B)W)(sw:le G(it 290 B)V)
 (use:forall J f,mv G J f->forall y,le J y(it 32(rn f B))->
  derives J(fact(rn f H)(Succ(rn f V)) Code[rn f n;rn f x;y])->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply(SeedTyping.from_typing _ _ _ _ _ _ _ _ _ _ _ _ _ raw six row).
 intros J f m P K y dm sm _ er.
 pose proof(m _ raw)as dst;rewrite model_rename in dst.
 pose proof(m _ six)as dst_six;rewrite TypingViews.model_ren in dst_six.
 pose proof(m _ rw)as raw_room;pose proof(m _ sw)as six_room;cbn [rename_formula]in raw_room,six_room.
 rewrite ArithmeticTermTowerBounds.iterate_rename in raw_room,six_room.
 pose(view:=Guards.erasure _ _ _ _ _ _ _ _ _ _ _ _ _ dm sm dst dst_six raw_room six_room(m _ nr)(m _ size)er).
 exact(use J f m y(Guards.output_bound _ _ _ _(m _ size)(and_right _ _ _ view))(and_left _ _ _ view)).
Qed.
Print Assumptions select.
