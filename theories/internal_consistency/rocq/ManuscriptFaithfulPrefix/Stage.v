(** Lookup formation in the checker at the declaration's own binary digit.
    Its measured height is bounded by the physical declaration proof c. *)
From SourceInduction Require Import Assembler.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptFormationOperator Require Reserve.
From ManuscriptWeakPrice Require Price.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition data(e:env)d D X c l q:=And(digit(e 14)(e 13)(index 814(e 15)l)q)
 (And(Le(e 20)q)(And(Le(it Price.scope_levels q)(e 0))(Reserve.typed q d D X c))).
Definition bound(e:env):=Add(e 20)(e 12).
Definition template:=data(fun i=>Var(6+i))(Var 2)(Var 3)(Var 4)(Var 5)(Var 0)(Var 1).
Definition packet e d D X c:=RoundLogic.locals 2(bound e)template[d;D;X;c]e.
Lemma literal e d D X c w:RoundLogic.call template(RoundLogic.front 2 w++[d;D;X;c])e=data e d D X c(w 0)(w 1).
Proof. unfold template,data,RoundLogic.call;cbn [subst_formula];rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_subst,
 Reserve.applied,ArithmeticTermTowerBounds.iterate_subst;unfold index;cbn [subst_term];rewrite ArithmeticCallSyntax.numeral_subst;reflexivity. Qed.
Lemma moved e d D X c f:rename_formula f(packet e d D X c)=packet(act f e)(rn f d)(rn f D)(rn f X)(rn f c).
Proof. unfold packet;rewrite RoundLogic.locals_ren;reflexivity. Qed.
Lemma put G e d D X c l q (ls:derives G(Le l(e 20)))(qs:derives G(Le q(e 12)))(rows:derives G(data e d D X c l q)):
 derives G(packet e d D X c).
Proof.
 pose(w:=fun i:nat=>match i with 0=>l|_=>q end).
 apply(RoundLogic.introduce G 2 _ template _ _ w).
 - intros [|i] _;unfold bound;first[exact(transitive _ _ _ _ ls(ArithmeticAdditionCancellation.extend_right _ _ _))|
 exact(transitive _ _ _ _ qs(ArithmeticDigitBounds.extend_left _ _ _))].
 - rewrite literal;exact rows.
Qed.
Lemma read G e d D X c Z (old:derives G(packet e d D X c))
 (use:forall J f,mv G J f->forall l q,derives J(data(act f e)(rn f d)(rn f D)(rn f X)(rn f c)l q)->derives J(rename_formula f Z)):
 derives G Z.
Proof. eapply(RoundLogic.eliminate _ 2 _ _ _ _ _ old);intros J f m w fits rows;cbn [map]in rows;rewrite literal in rows;exact(use _ _ m _ _ rows). Qed.
