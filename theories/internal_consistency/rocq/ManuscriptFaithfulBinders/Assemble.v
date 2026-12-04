(** Introduce the bounded EA relation on the extended telescope. The same
    entering annotation and grade are used in each side of the lookup split. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors.
From ManuscriptFaithfulExtension Require Bindings.
From ManuscriptFaithfulMeasured Require Contract.
From ManuscriptFaithfulCases Require Measured.
From ManuscriptFaithfulPrefix Require Offer.
From ManuscriptFaithfulBinderWrites Require Write.
From ManuscriptFaithfulBinders Require Opening Branches.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=(binary GExtend).

Theorem install G t tags a c W P V K D E A g b (F:Opening.frame G t tags a c)
 (s:Write.inputs G t tags(t 20)(t 21)W P V K(a 0)(a 1)(a 4)D E A g b)
 (prior:forall J f,mv G J f->forall k X,derives J(fact(rn f(t 21))(Succ(rn f(t 20)))Lookup[rn f(a 1);k;X])->
  derives J(Offer.result (act f t)(rn f tags)(rn f(a 0))(rn f(a 1))X(rn f c))):
 derives G(Contract.context t tags(t 20)(t 21)W P V K(a 3)(ext(a 1)(a 4))(ext D A)(ext E g)).
Proof.
 eapply(Measured.extend G t tags(t 20)(t 21)W P V K(a 3)(a 1)(a 4)(ext D A)(ext E g)
  (Opening.source _ _ _ _ _ F)).
 - intros J f m p offered [[ix hit] shift].
   rewrite !ArithmeticBinaryConstructors.binary_rename.
   exact(Branches.newest _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Opening.move _ _ _ _ _ _ _ m F)
     (Write.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m s)_ _ _
     (Measured.chosen _ _ _ _ _ _ _ offered)hit).
 - intros J f m p k X offered [[[[[ix hit] tail] shift] low] size].
   rewrite !ArithmeticBinaryConstructors.binary_rename.
   exact(Branches.older _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Opening.move _ _ _ _ _ _ _ m F)
     (Write.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m s)_ _ _
     (Measured.chosen _ _ _ _ _ _ _ offered)k X tail shift(prior J f m k X tail)).
Qed.
Print Assumptions install.
