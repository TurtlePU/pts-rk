(** Open both paid paths from the same four selected erasures. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceStageSelection ArithmeticEquality ArithmeticDomainSyntax.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews.
From ManuscriptProjectionCost Require Packet.
From ManuscriptUntaggedEquality Require Sites.
From ManuscriptHitGeneration Require Retype.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation L:=and_left. Local Abbreviation R:=and_right.
Record physical G V H n A B C D cap aa bb cc dd l r:Type:={
 da:derives G(erases V H n A aa); dc:derives G(erases V H n C cc);
 fb:derives G(erases V H(Succ n)B bb); fd:derives G(erases V H(Succ n)D dd);
 domain:derives G(Sites.signed V H n l aa cc); codomain:derives G(Sites.signed V H(Succ n)r bb dd);
 domain_price:derives G(Le l cap); codomain_price:derives G(Le r cap)
}.
Local Ltac flatten:=repeat match goal with
 | h:context[rn _ (rn _ _)]|-_=>rewrite ArithmeticEquality.rename_term_comp in h
 | |-context[rn _ (rn _ _)]=>rewrite ArithmeticEquality.rename_term_comp end.
Theorem open_rows G V H z n A B C D Z (known:derives G(Packet.fields V H V H z n A B C D))
 (use:forall J f,moves G J f->forall aa bb cc dd l r,
 physical J(rn f V)(rn f H)(rn f n)(rn f A)(rn f B)(rn f C)(rn f D)(rn f z)aa bb cc dd l r->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Retype.read_fields _ _ _ _ _ _ _ _ _ _ known);intros J f m aa bb cc dd all.
 pose(p1:=R _ _ _ all);pose(p2:=R _ _ _ p1);pose(p3:=R _ _ _ p2);pose(p4:=R _ _ _ p3).
 eapply(Sites.take _ _ _ _ _ _ _ _ (L _ _ _ p4));intros I g l u lfit lrow.
 pose proof(u _ (R _ _ _ p4))as remain;rewrite Sites.answer_ren in remain.
 eapply(Sites.take _ _ _ _ _ _ _ _ remain);intros C0 j r v rfit rrow.
 rewrite !ArithmeticDomainSyntax.rename_formula_comp.
 apply(use C0 _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m u)v)
  (rn j(rn g aa))(rn j(rn g bb))(rn j(rn g cc))(rn j(rn g dd))(rn j l)r).
 constructor.
 1-4:first[pose proof(v _ (u _ (L _ _ _ all)))as c;rewrite !erases_ren in c;flatten;exact c|
   pose proof(v _ (u _ (L _ _ _ p1)))as c;rewrite !erases_ren in c;flatten;exact c|
   pose proof(v _ (u _ (L _ _ _ p2)))as c;rewrite !erases_ren in c;cbn [rn]in c;flatten;exact c|
   pose proof(v _ (u _ (L _ _ _ p3)))as c;rewrite !erases_ren in c;cbn [rn]in c;flatten;exact c].
 - pose proof(v _ lrow)as t;unfold Sites.signed in t;rewrite fact_rename in t;cbn [map rn]in t;flatten;exact t.
 - unfold Sites.signed in rrow|-*;cbn [rn]in rrow;flatten;exact rrow.
 - pose proof(v _ lfit)as lp;cbn [rename_formula]in lp;flatten;exact lp.
 - flatten;exact rfit.
Qed.
Print Assumptions open_rows.
