(** Compare both the classifier wire and its decoded grade at separately
    selected original formations of the same unchecked source term. *)
From Stdlib Require Import List.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptChosenClassifier Require Choice.
From ManuscriptFormationHeight Require Depth.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Record selected G (e:env) tags d C s x g := Select {
 code:term; rank:term; marks:term; height:term;
 formed:derives G(Faithful.formed(e 0)(e 1)tags d C s rank code x marks g);
 measured:derives G(Depth.tree(e 18)(e 19)code height);
 paid:derives G(Le height(e 8))
}.
Theorem compare G e tags d C s x i y j n (trace:Agreement.trace G e tags)
 (depth:derives G(fact(e 1)(Succ(e 0))Natural[d;n]))
 (a:selected G e tags d C s x i)(b:selected G e tags d C s y j):
 derives G(And(Eq x y)(Eq i j)).
Proof.
 destruct trace as [entry room tagger].
 destruct a as [p ac l h af am ap],b as [q bc m k bf bm bp].
 pose(result:=Choice.agreement G e tags h k d C s ac bc p q x l y m i j n entry room tagger ap bp am bm depth af bf).
 exact(and_intro _ _ _ (and_left _ _ _ result)(and_right _ _ _(and_right _ _ _ result))).
Qed.
Print Assumptions compare.
