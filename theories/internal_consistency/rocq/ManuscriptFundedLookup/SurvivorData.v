(** Lookup transport is conditional on the two actual contexts at a digit.
    Inverting a successor Context discharges the condition at its predecessor. *)
From Stdlib Require Import List.
From ManuscriptFundedLookup Require Digit.
From ManuscriptPassTelescope Require Survivors LookupBanks.
From ManuscriptCutTip Require Scoped.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundPath.
From PTSrk.SelfConsistency Require Import ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticClauseFormula.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation st:=subst_term.
Definition n (p:env)i:=Add(p 13)i.
Definition condition p v i:=Imp(LookupBanks.rows p 0 Context[Succ(n p i);v 1])
 (Imp(LookupBanks.rows p 6 Context[n p i;v 3])(Survivors.mapped p i(v 1)(v 3)(v 4))).
Definition point p v i:=And(Scoped.account(p 0)(p 12)i(n p i)(v 4))(condition p v i).
Definition test:=point(tailvars 6)Var(Var 5).
Lemma map_sub p i C D u f:subst_formula f(Survivors.mapped p i C D u)=
 Survivors.mapped(mapped(st f)p)(st f i)(st f C)(st f D)(st f u).
Proof.
 unfold Survivors.mapped;rewrite ArithmeticUniversalBlocks.block_subst,Survivors.point_sub,!ArithmeticGroundHornSyntax.lifted_up.
 unfold Survivors.point,LookupBanks.rows,Survivors.map_env,mapped;rewrite !ArithmeticGroundHornSyntax.lifted_up;reflexivity.
Qed.
Lemma point_sub p v i f:subst_formula f(point p v i)=point(mapped(st f)p)(mapped(st f)v)(st f i).
Proof. unfold point,condition,LookupBanks.rows;cbn [subst_formula];rewrite Scoped.account_sub,!fact_subst,map_sub;reflexivity. Qed.
Lemma literal p v i:Digit.holds test p v i=point p v i.
Proof. unfold Digit.holds,test,RoundLogic.call at 1;rewrite point_sub;reflexivity. Qed.
Lemma small:bounded test.
Proof. unfold test,point,condition,Scoped.account;repeat first[apply bounded_imp|apply bounded_and|apply fact_bounded|apply Survivors.small|constructor]. Qed.
